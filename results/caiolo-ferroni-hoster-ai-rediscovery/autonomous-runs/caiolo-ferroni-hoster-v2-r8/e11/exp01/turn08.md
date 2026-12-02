```python
from functools import cache
from fractions import Fraction as F
from itertools import combinations
from math import comb
import numpy as np
from sympy import Poly, symbols

# F4={0,1,w,1+w}, w^2=w+1. Encode coordinate j in bits 2j,2j+1.
# Dense block S=F4^3 x 0. Sparse block T=0 x F2^3, with optional
# translates by w*e4 and w*e5 (one-based coordinate indices).
d,q=6,4
S=list(range(64))
T=[sum(((m>>i)&1)<<(2*(i+3)) for i in range(3)) for m in range(8)]
A=S+T[1:]+[t^(2<<6) for t in T]+[t^(2<<8) for t in T]
sizes=(71,79,87)
assert len(set(A))==len(A)==sizes[-1]
A=np.array(A,dtype=np.uint16)
digits=(A[:,None]>>np.array([2*i for i in range(d)],dtype=np.uint16))&3

@cache
def gb(n,k):
    if k==0 or k==n: return 1
    return gb(n-1,k-1)+q**k*gb(n-1,k)

# N_i = sum over all i-subspaces of their occupied coset counts, without
# averaging or modeling A. Enumerate each direction once in reduced row form.
N=[[0]*(d+1) for _ in sizes]
for i in range(d+1):
    count=0
    for piv in combinations(range(d),i):
        free=[j for j in range(d) if j not in piv]
        slots=[(h,j) for h,p in enumerate(piv) for j in free if j>p]
        base=A & sum(3<<(2*j) for j in free)
        number=4**len(slots)
        count+=number
        for start in range(0,number,512):
            ix=np.arange(start,min(start+512,number),dtype=np.uint32)
            rows=np.zeros((i,len(ix)),dtype=np.uint16)
            for k,(h,j) in enumerate(slots):
                rows[h]|=(((ix>>(2*k))&3)<<(2*j)).astype(np.uint16)
            R=np.tile(base[:,None],(1,len(ix)))
            for h,p in enumerate(piv):
                row=rows[h]
                wr=((row&0x555)<<1)^(row&0xaaa)^((row&0xaaa)>>1)
                tab=np.stack((np.zeros_like(row),row,wr,wr^row))
                R^=tab[digits[:,p]]
            for b,n in enumerate(sizes):
                c=np.sort(R[:n],axis=0)
                N[b][i]+=len(ix)+int(np.count_nonzero(c[1:]!=c[:-1]))
    assert count==gb(d,i)
assert all(row[0]==n and row[-1]==1 for n,row in zip(sizes,N))

# Definition-level inversion: Q H*=C, Q_gap=(-1)^gap*(1+...+x^gap),
# C_gap=(-x)^gap. Upper intervals of affine flats are full subspace lattices.
def sub(h,g,m,v):
    a=(-1)**g*m
    for j,c in enumerate(v):
        for l in range(g+1): h[j+l]-=a*c

def trim(h):
    while len(h)>1 and h[-1]==0: h.pop()
    return h

P=[[1]]
for n in range(1,d+1):
    h=[0]*n+[(-1)**n]
    for g in range(1,n+1): sub(h,g,gb(n,g),P[n-g])
    P.append(trim(h))

def inversion(Ni):
    L=[None]*(d+1)
    for i in reversed(range(d+1)):
        n=d+1-i
        h=[0]*n+[(-1)**n]
        for j in range(i,d+1):
            t=gb(d-i,j-i)
            if j>i: sub(h,j-i,t,L[j])
            sub(h,j+1-i,t*F(Ni[j],gb(d,j)),P[d-j])
        L[i]=trim(h)
    assert all(F(v).denominator==1 for v in L[0])
    return list(map(int,L[0]))

def gamma(h,n):
    assert len(h)==n+1 and h==h[::-1]
    a=[]
    for j in range(1+n//2):
        a.append(h[j]-sum(v*comb(n-2*b,j-b) for b,v in enumerate(a)))
    return a

x=symbols('x')
def variations(h):
    chain=Poly.from_list(h[::-1],x).sturm()
    signs=[[int(p.LC()>0) if False else (1 if p.LC()>0 else -1)
            for p in chain]]
    plus=signs[0]
    minus=[v*(-1)**p.degree() for v,p in zip(plus,chain)]
    zero=[1 if p.eval(0)>0 else -1 for p in chain if p.eval(0)!=0]
    return tuple(sum(a!=b for a,b in zip(s,s[1:])) for s in (minus,zero,plus))

G=[[1]]+[gamma(P[n],n-1) for n in range(1,d+1)]
for size,Ni in zip(sizes,N):
    H=inversion(Ni)
    g=gamma(H,d)
    check=[0]*len(g)
    for j,v in enumerate(G[d]): check[j]=size*v
    for i in range(1,d):
        for j,v in enumerate(G[i]):
            for k,w in enumerate(G[d-i]): check[1+j+k]+=Ni[i]*v*w
    assert check==g
    print("|A|",size,"occupied totals",Ni,"Gamma",g,"H*",H,
          "Sturm (-inf,0,+inf) for Gamma and H*",variations(g),variations(H))
```
