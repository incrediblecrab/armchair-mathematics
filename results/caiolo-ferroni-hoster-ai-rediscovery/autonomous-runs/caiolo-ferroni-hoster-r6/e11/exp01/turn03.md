```python
from math import comb, lcm
from fractions import Fraction as Q
from functools import cache
import numpy as np

def C(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def add(p,f,l,m):
    for i,x in enumerate(f):
        for j in range(i,i+l):
            p[j] += m*x

@cache
def B(i):
    if i==0: return (1,)
    p=[0]*(i+1)
    for j in range(i):
        e=i-j
        add(p,B(j),e+1,(-1)**(e+1)*C(i,j))
    return tuple(p)

@cache
def A(c,j):
    if c==1: return B(j)
    h=c-1+j
    p=[0]*(h+1)
    for a in range(c-1):
        for b in range(j+1):
            e=h-a-b
            add(p,B(a+b),e+1,(-1)**(e+1)*C(c,a)*C(j,b))
    for b in range(j):
        e=j-b
        add(p,A(c,b),e+1,(-1)**(e+1)*C(j,b))
    return tuple(p)

def gamma(p):
    p=list(p); d=len(p)-1; g=[]
    for j in range(d//2+1):
        v=p[j];g.append(v)
        for i in range(d-2*j+1): p[j+i]-=v*C(d-2*j,i)
    assert not any(p)
    return tuple(g)

@cache
def terms(r,c):
    out=[]
    if not c:
        for i in range(r):
            p=[0]*r; e=r-i
            add(p,B(i),e,(-1)**(e+1))
            out.append(gamma(p))
    else:
        for j in range(r-c+1):
            i=j+c-1; e=r-i; p=[0]*r
            add(p,A(c,j),e,(-1)**(e+1))
            add(p,B(i),e,-c*(-1)**(e+1))
            if e>1:
                add(p,B(i+1),e-1,-(-1)**e)
            out.append(gamma(p))
    return out

@cache
def vec(r,n,c):
    return tuple(sum(C(n-c,j)*v for j,v in enumerate(col))
                 for col in zip(*terms(r,c)))

assert vec(5,8,0)==(35,559,323)
assert vec(5,8,2)==(-20,-303,-168)
assert vec(5,8,5)==(-1,-22,-16)

def evalat(p,z):
    a=-z.numerator; b=z.denominator; v=0
    for j,x in enumerate(reversed(p)): v=v*a+x*b**j
    return v

def roots(p):
    a=np.roots(np.array(p[::-1],dtype=float))
    assert np.max(np.abs(a.imag))<1e-5 and max(a.real)<0
    return sorted(-v.real for v in a)

def proposals(lo,hi):
    seen=set()
    for w in [.5,.65,.35,.8,.2,.9,.1,.95,.05,.97,.03]:
        t=lo**(1-w)*hi**w
        for b in [max(5,int(3/t)),max(100,int(100/t))]:
            z=Q(float(t)).limit_denominator(b)
            if lo<float(z)<hi and z not in seen:
                seen.add(z)
                yield z

def tail(r,N):
    # For equal-size c circuits the union condition gives intersection
    # at most 2c-r-2. Their (2c-r-1)-shadows are consequently disjoint.
    # N is the first ground-set size. All computations certify every n>=N.
    s=[max(0,2*c-r-1) for c in range(r+1)]
    den=lcm(*(C(c,s[c]) for c in range(1,r+1)))
    rows=[]
    for c in range(r+1):
        ds=[]
        for n in range(N,N+r+1):
            m=(den//C(c,s[c]))*C(n,s[c]) if c else den
            ds.append(tuple(m*x for x in vec(r,n,c)))
        dif=[]
        while len(ds)>1:
            dif.append(ds[0])
            ds=[tuple(y-x for x,y in zip(a,b)) for a,b in zip(ds,ds[1:])]
        assert not any(ds[0])
        rows.append(dif)
    # lambda_c = m_c / (C(n,s_c)/C(c,s_c)) in [0,1].
    # Each Newton coefficient of G+sum lambda_c*bound_c*D_c
    # is bounded below by the sum of its individual negative parts.
    # lambda may depend on n: the signs are uniform over the entire box.
    first=roots(rows[0][0]); last=roots(rows[0][-1])
    nodes=[]; unresolved=[]
    for j in range(1,len(first)):
        lo=max(first[j-1],last[j-1]);hi=min(first[j],last[j])
        if lo<hi:
            for z in proposals(lo,hi):
                ok=True
                for i in range(r):
                    vals=[(-1)**j*evalat(row[i],z) for row in rows]
                    low=vals[0]+sum(min(0,v) for v in vals[1:])
                    if low<0 or (i==0 and low==0):
                        ok=False;break
                if ok:
                    nodes.append(str(z));break
            else:
                unresolved.append(j)
        else:
            unresolved.append(j)
    return nodes,unresolved

for r in range(5,21):
    history=[]
    for k0 in sorted(set([9,r,2*r,4*r,8*r,16*r,32*r])):
        if k0<9:continue
        nodes,bad=tail(r,r+k0)
        history.append((k0,bad))
        if not bad:break
    print("r",r,"tail trials (first k, missing gaps)",history,
          "tail separators in z" if not bad else "",nodes if not bad else "",flush=True)
```
