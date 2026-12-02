```python
from itertools import product
from functools import cache
from fractions import Fraction
from math import comb, prod
import numpy as np

@cache
def gb(n,k,q):
    if k == 0 or k == n:
        return 1
    return gb(n-1,k-1,q) + q**k * gb(n-1,k,q)

def incidence_gamma(r, states, rank, ext):
    # U = (zeta^rev)^sgn, V = zeta^sgn, so the dual kernel is U^-1 V.
    # Definition 2.4 gives H* = D^-1 U, D = (xU-V)/(x-1).
    # D_st = (-1)^d (1+x+...+x^d) times the extension count.
    states = sorted(states,key=rank) + [None]
    ranks = [rank(s) for s in states[:-1]] + [r]
    h = (r-1)//2
    col = [None]*len(states)
    col[-1] = [1]+[0]*h
    for i in reversed(range(len(states)-1)):
        gap = r-ranks[i]
        p = [0]*(h+1)
        if gap <= h:
            p[gap] = (-1)**gap
        for j in range(i+1,len(states)):
            d = ranks[j]-ranks[i]
            if not d:
                continue
            n = 1 if states[j] is None else ext(states[i],states[j])
            if not n:
                continue
            a = -(-1)**d * n
            v = col[j]
            w = 0
            for k in range(h+1):
                w += v[k]
                if k>d:
                    w -= v[k-d-1]
                p[k] += a*w
        col[i] = p
    g = []
    for k, v in enumerate(col[0]):
        g.append(v-sum(a*comb(r-1-2*j,k-j) for j,a in enumerate(g)))
    return tuple(g)

@cache
def distinct(b, qs, r, delete):
    states = [s for s in product(range(2), *(range(h+1) for h in b))
              if sum(s)<r and not (delete and s[0] and sum(s)==1)]
    def ext(s,t):
        if any(a>k for a,k in zip(s,t)):
            return 0
        return prod(gb(h-a,k-a,q)*q**((1-t[0])*(k-a))
                    for h,a,k,q in zip(b,s[1:],t[1:],qs))
    return incidence_gamma(r,states,sum,ext)

@cache
def many(m,q,delete):
    rank = lambda s:s[0]+s[1]+2*s[2]
    states = [s for s in product(range(2),range(7),range(4))
              if sum(s[1:])<=m and rank(s)<7
              and not (delete and s==(1,0,0))]
    def ext(s,t):
        e,i,j = s
        f,I,J = t
        if e>f or j>J:
            return 0
        n = 0
        for w in range(min(i,J-j)+1):
            u,v = I-i+w,J-j-w
            if u>=0 and u+v<=m-i-j:
                n += (comb(i,w)*comb(m-i-j,u)*comb(m-i-j-u,v)
                      *(q+1)**u*q**((1-f)*(u+2*v+w)))
        return n
    return incidence_gamma(7,states,rank,ext)

def newton(A,i):
    v = np.moveaxis(A,i,0)
    out = np.empty_like(v)
    for j in range(len(out)):
        out[j] = v[0]
        v = v[1:]-v[:-1]
    return np.moveaxis(out,0,i)

def make(name,fn,base,degrees,delete):
    shape = tuple(v+1 for v in degrees)
    vals = [fn(*(a+b for a,b in zip(base,k)),delete) for k in np.ndindex(shape)]
    A = np.array(vals,dtype=object).reshape(shape+(-1,))
    for i in range(len(shape)):
        A = newton(A,i)
    return name+(" deleted" if delete else " retained"), A.reshape((-1,A.shape[-1])).tolist()

planes = lambda x,y,z,d:distinct((2,2,2),tuple(sorted((x,y,z))),7,d)
spaces = lambda x,y,d:distinct((3,3),tuple(sorted((x,y))),6,d)
assert planes(2,4,16,True)==(2097024,60081021,158630010,30088980)
assert spaces(2,2,True)==(7008,103260,120774)
assert many(3,2,False)==(512,20800,72171,17388)

groups = [make(name,fn,base,deg,d)
          for name,fn,base,deg in [
              ("three planes",planes,(2,2,2),(3,3,3)),
              ("two 3-spaces",spaces,(2,2),(6,6)),
              ("many planes",many,(3,2),(6,12))]
          for d in (True,False)]
trials = sorted({Fraction(p,q) for p in range(1,25) for q in range(1,65)},
                key=lambda f:(f.numerator+f.denominator,f))
def values(rows,f):
    k = len(rows[0])-1
    weights = [(-f.numerator)**j*f.denominator**(k-j) for j in range(k+1)]
    return [sum(a*b for a,b in zip(row,weights)) for row in rows]
def signature(rows,f):
    v = values(rows,f)
    if v[0]>0 and min(v)>=0:
        return 1
    if v[0]<0 and max(v)<=0:
        return -1
    return 0

def brackets(items):
    rows = sum((v for _,v in items),[])
    k = len(rows[0])-1
    neg=[]; pos=[]
    for f in trials:
        s = signature(rows,f)
        if s<0:
            neg.append(f)
        elif s>0:
            pos.append(f)
        if k==2 and neg:
            break
        if k==3 and any(a<b for a in neg for b in pos):
            break
    if k==2 and neg:
        points = [neg[0]]
    elif k==3 and any(a<b for a in neg for b in pos):
        points = list(next((a,b) for a in neg for b in pos if a<b))
    else:
        print("No common brackets on tested rational grid:",[n for n,_ in items])
        return
    print("Sign certificate at t=0,",", ".join(str(-f) for f in points),", -infinity")
    for name,rr in items:
        columns = [[row[0] for row in rr]]
        for j,f in enumerate(points,1):
            columns.append([(-1)**j*v for v in values(rr,f)])
        columns.append([row[-1] for row in rr])
        print(name,"(base coefficient, minimum Newton coefficient, #zero):",
              [(c[0],min(c),c.count(0)) for c in columns])
        assert all(c[0]>0 and min(c)>=0 for c in columns)

for k in (3,2):
    items = [(n,v) for n,v in groups if len(v[0])==k+1]
    brackets(items)
    for i in range(0,len(items),2):
        brackets(items[i:i+2])
```
