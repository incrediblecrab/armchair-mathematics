```python
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, lcm
import numpy as np
from scipy.optimize import linprog

names = ("18","28","36","38","46","68")
words = (("","5","45","345","2345","12345"), ("","5","45","345","2345"),
         ("","4","34","46","346"), ("","5","45","345"), ("","4","46"), ("","6","56"))
S = [[tuple(int(str(j) in w) for j in range(1,7)) for w in W] for W in words]
base = (2,2,4,3,5,1)
z = (1,2,5,9,5,5)
step = (1,0,1,0,0,-1)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))
def rational(x):
    return Fraction(float(x)).limit_denominator(100000)

# H >= sum_i base_i max(w.S_i) - min_s w.(z+s*step).
# Use the LP only to propose w; the degree bound uses checked integers.
ineq = []
for i in range(6):
    for v in S[i]:
        ineq.append([*v,*[-int(i==j) for j in range(6)],0])
for s in (-1,1):
    ineq.append([-x-s*y for x,y in zip(z,step)]+list(base)+[-1])
def degrees(pair,vs):
    losses = [(i,sub(v,w)) for i,v in zip(pair,vs) for w in S[i] if w!=v]
    A = ineq+[[-x for x in d]+[0]*7 for i,d in losses]
    bounds = []
    for idx in pair:
        b = [0]*len(ineq)+[-int(i==idx) for i,d in losses]
        opt = linprog([0]*12+[1],A_ub=A,b_ub=b,bounds=(None,None),method="highs")
        if not opt.success:
            # Verify nonexposure by an exact positive dependence on losses.
            E = [[d[j] for i,d in losses] for j in range(6)]+[[1]*len(losses)]
            cert = linprog([0]*len(losses),A_eq=E,b_eq=[0]*6+[1],method="highs")
            assert cert.success, (pair,vs,opt.message)
            y = list(map(rational,cert.x))
            assert min(y)>=0 and [dot(e,y) for e in E]==[0]*6+[1]
            return None
        w = list(map(rational,opt.x[:6]))
        scale = lcm(*(x.denominator for x in w))
        w = tuple(int(scale*x) for x in w)
        assert all(dot(w,d)>=scale*int(i==idx) for i,d in losses)
        H = sum(m*max(dot(w,v) for v in A0) for m,A0 in zip(base,S))
        bounds.append((H-dot(w,z)+abs(dot(w,step)))//scale)
    return tuple(bounds)

@cache
def B(n,k):
    return comb(n,k) if 0<=k<=n else 0

# h2 mandatory main chains. Of the h4-h2 other 4's, k belong to
# 36/46 and i of these are 46. Of the 68 copies, v use height 5.
# The optional 3's and 6's are now ordinary subset choices.
def row(p,h):
    A,Bb,C,D,E,F = p
    h1,h2,h3,h4,h5,h6 = h
    I,H,T = h4-h2,h5-h2,A+Bb+D-h2
    out = []
    for s in (-1,0,1):
        x,y = h3+s-h2,h6-s
        total = 0
        for k in range(max(0,I-H,y-F),min(I,C+E)+1):
            c3 = sum(B(C,k-i)*B(E,i)*B(I-i,x)
                     for i in range(max(0,k-C),min(E,k,I-x)+1))
            if c3:
                c6 = sum(B(F,v)*B(T,H-v)*B(H-v,I-k)*B(k+F-v,y-v)
                         for v in range(max(0,H-T),min(F,H-I+k,y)+1))
                total += c3*c6
        out.append(B(A,h1+s)*B(A+Bb-h1-s,h2-h1-s)*total)
    return out
assert row(base,z)==[1444800,3066600,359000]

def differences(arr):
    V=arr.copy()
    for ax in (0,1):
        W=np.moveaxis(V,ax,0)
        data=W.copy()
        for i in range(len(W)):
            W[i]=data[0]
            data=data[1:]-data[:-1]
    return V
@cache
def pascal(n):
    return np.array([[B(i,j) for j in range(n+1)] for i in range(2*n+1)],dtype=object)

def certify(pair,vs,degs):
    a,b=degs
    grid=np.empty((a+1,b+1,3),dtype=object)
    def evaluate(n,m):
        p=list(base)
        p[pair[0]]+=n
        p[pair[1]]+=m
        return row(p,tuple(t+n*v+m*w for t,v,w in zip(z,*vs)))
    for n,m in product(range(a+1),range(b+1)):
        grid[n,m]=evaluate(n,m)
    co=differences(grid)
    assert np.all(co>=0)
    L,M,R=[pascal(a)@co[:,:,s]@pascal(b).T for s in range(3)]
    assert [L[-1,-1],M[-1,-1],R[-1,-1]]==evaluate(2*a,2*b)
    U,V=differences(M*M),differences(L*R)
    assert np.all(U>=0) and np.all(V>=0)
    ratio=min(Fraction(u,v) for u,v in zip(U.flat,V.flat) if v)
    witness=np.argwhere(M*M<L*R)
    if len(witness):
        n,m=map(int,witness[0])
        print("WITNESS",pair,vs,n,m,evaluate(n,m),flush=True)
    return ratio,int(np.count_nonzero(U-V)),int(np.count_nonzero(U<V))

total=excluded=nonzero=negative=0
worst=None
for pair in combinations(range(6),2):
    i,j=pair
    stats=[]
    impossible=0
    for I,J in product(range(len(S[i])),range(len(S[j]))):
        vs=S[i][I],S[j][J]
        ds=degrees(pair,vs)
        if ds is None:
            impossible+=1
            continue
        r,nz,neg=certify(pair,vs,ds)
        stats.append((r,I,J,ds))
        nonzero+=nz
        negative+=neg
        if neg:
            print("needs stronger certificate:",names[i],I,names[j],J,r,neg)
    total+=len(stats)
    excluded+=impossible
    low=min(stats)
    if worst is None or low[0]<worst[0]:
        worst=(low[0],names[i],words[i][low[1]],names[j],words[j][low[2]],low[3])
    print("pair",names[i],names[j],"exposed/excluded",len(stats),impossible,
          "lowest coefficient ratio, vertices, degree bounds",low,flush=True)
print("totals: exposed, excluded, nonzero determinant differences, negative:",
      total,excluded,nonzero,negative)
print("uniform pair ratio lower bound, attaining coefficient comparison's vertices:",worst)
```
