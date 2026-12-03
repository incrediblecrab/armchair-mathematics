```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np
from pysat.solvers import Solver

G=(1,2,252)
H=(1,2,12,48,192,768)
examples=[
    ([(7,6),(9,7),(10,5),(17,8),(18,9),(33,4),(34,3),(65,0),(66,4),(129,1),(130,2)],
     [(85,4),(106,6),(408,7),(131,1),(262,2),(289,5),(521,2),(530,3),(644,6),(36,0),(160,2),(320,3),(544,7),(576,5)]),
    ([(3,0),(5,3),(6,5),(9,9),(10,4),(17,1),(18,2),(33,5),(34,3),(65,8),(66,7),(129,6),(130,8)],
     [(341,5),(426,3),(536,4),(545,6),(578,1),(644,2),(3,2),(6,6),(9,7),(18,7),(36,7),(72,6),(96,4),(129,4),(144,0)])
]
N=19
p=1<<18
U=(1<<N)-1
def pts(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(t):
    return sum(1<<i for i in t)
def flats(R,B):
    L=[p|g for g in G]+[p|(h<<8) for h in H]
    L.extend(r|(1<<(8+k)) for r,k in R)
    L.extend((b<<8)|(1<<k) for b,k in B)
    assert all((l&m).bit_count()<=1 for l,m in combinations(L,2))
    E={tuple(t) for l in L for t in combinations(pts(l),2)}
    L.extend(mask(t) for t in combinations(range(N),2) if t not in E)
    assert sum(comb(l.bit_count(),2) for l in L)==comb(N,2)
    return L

W=np.arange(1<<N,dtype=np.int32)
bits=np.fromiter((i.bit_count() for i in range(1<<N)),np.int8)
def violations(L):
    mel=np.zeros(len(W),dtype=np.int16)
    hir=np.zeros_like(mel)
    mx=np.zeros_like(bits)
    for l in L:
        t=bits[W&l]
        mel+=np.where(t>=2,3-t,0)
        hir+=np.where(t==2,4,np.where(t==3,3,-4*np.maximum(t-4,0)))
        mx=np.maximum(mx,t)
    ds=(mel-3,hir-4*bits)
    tests=((ds[0]<0)&(mx<bits)&(bits>=3),
           (ds[1]<0)&(mx<=bits-3)&(bits>=5))
    for desc,v,sc in zip(('Melchior','Hirzebruch times four'),tests,ds):
        ind=np.flatnonzero(v)
        print(desc,'violating restrictions by size',sorted(Counter(map(int,bits[ind])).items()))
        if len(ind):
            s=int(min(ind,key=lambda j:(bits[j],sc[j],j)))
            h=Counter((s&l).bit_count() for l in L)
            print('smallest witness',list(pts(s)),'t_k',{k:x for k,x in sorted(h.items()) if k>=2},
                  'slack',int(sc[s]))
    # Conditional averages: sample red outside the six-point p-group, red
    # inside it, blue, and p, each with a prescribed sample count. Report
    # an inequality only when every individual sample is eligible.
    key=(bits[W&3].astype(np.int32)*7+bits[W&252])*11+bits[(W>>8)&1023]
    key=key*2+(W>>18)
    den=np.bincount(key)
    for j,(sc,eligible) in enumerate(zip(ds,[(mx<bits)&(bits>=3),(mx<=bits-3)&(bits>=5)])):
        failures=[]
        for k in range(len(den)):
            if not den[k]:continue
            ix=key==k
            if np.all(eligible[ix]):
                s=int(sc[ix].sum())
                if s<0:
                    t=k//2
                    failures.append(((t//77,(t//11)%7,t%11,k%2),s,int(den[k])))
        print(('M','H')[j],'four-stratum average violations',len(failures),'examples',failures[:6])

def chi_id(T):
    t=tuple(sorted(T))
    neg=sum(T[i]>T[j] for i,j in combinations(range(3),2))%2
    return t,neg

def parity(L,S):
    S=tuple(S)
    bitS=mask(S)
    col={t for l in L for t in combinations(pts(l&bitS),3)}
    ix={t:i for i,t in enumerate(t for t in combinations(S,3) if t not in col)}
    basis={}
    equations=0
    for l in L:
        seq=list(pts(l&bitS))
        out=list(pts(bitS&~l))
        if len(seq)<3 or len(out)<2:continue
        for u,v in combinations(seq,2):
            if (u,v)==tuple(seq[:2]):continue
            for z in out[1:]:
                # All ordered pairs on one projective line give proportional
                # cross products. Their sign ratio does not depend on z.
                terms=[chi_id(t) for t in ((u,v,z),(seq[0],seq[1],z),
                                           (u,v,out[0]),(seq[0],seq[1],out[0]))]
                w=sum(1<<ix[t] for t,_ in terms)
                rhs=sum(k for _,k in terms)%2
                equations+=1
                while w:
                    i=w.bit_length()-1
                    if i not in basis:
                        basis[i]=(w,rhs)
                        break
                    a,b=basis[i];w^=a;rhs^=b
                if not w and rhs:return False,equations,len(basis)
    return True,equations,len(basis)

def gp(L,S):
    S=tuple(S);bitS=mask(S)
    zeros={t for l in L for t in combinations(pts(l&bitS),3)}
    ids={t:i for i,t in enumerate((t for t in combinations(S,3) if t not in zeros),1)}
    def lit(T):
        t,neg=chi_id(T)
        i=ids.get(t,0)
        return -i if neg else i
    clauses=[]
    # Independent reorientation pivots over F2.
    piv={}
    for t,i in ids.items():
        w=mask(t)
        while w and w.bit_length() in piv:w^=piv[w.bit_length()]
        if w:piv[w.bit_length()]=w;clauses.append([i])
    for u in S:
        for i,j,k,h in combinations([q for q in S if q!=u],4):
            ts=[(lit((u,i,j)),lit((u,k,h))),(-lit((u,i,k)),lit((u,j,h))),
                (lit((u,i,h)),lit((u,j,k)))]
            ts=[(a,b) for a,b in ts if a and b]
            if not ts:continue
            for target in (-1,1):
                for ch in product((-1,1),repeat=len(ts)):
                    clauses.append([v for s,(a,b) in zip(ch,ts) for v in (s*a,s*target*b)])
    with Solver(name='cadical195',bootstrap_with=clauses) as so:
        return bool(so.solve()),len(clauses)

for i,(R,B) in enumerate(examples,1):
    print('cover',i,flush=True)
    L=flats(R,B)
    violations(L)
    st=tuple(range(N))
    q=parity(L,st)
    print('full determinant parity (consistent,equations processed,rank)',q,flush=True)
    if q[0]:
        ok,sz=gp(L,st)
        print('full chirotope SAT',ok,'clauses',sz,flush=True)
        if ok:continue
        fails=lambda t:not gp(L,t)[0]
    else:fails=lambda t:not parity(L,t)[0]
    for v in reversed(st):
        d=tuple(w for w in st if w!=v)
        if fails(d):st=d
    remap={v:k for k,v in enumerate(st)}
    triples=sorted(tuple(remap[w] for w in t) for l in L for t in combinations(pts(l&mask(st)),3))
    print('deletion-minimal obstruction original labels',st,'local zero triples',triples,
          'parity',parity(L,st),'GP (SAT,clauses)',gp(L,st),flush=True)
```
