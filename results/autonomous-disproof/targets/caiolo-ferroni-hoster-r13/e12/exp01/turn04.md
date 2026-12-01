```python
from math import comb, sqrt, floor, log2
from fractions import Fraction as Q
from collections import Counter
import numpy as np
import time

# Tail test for the same histogram weights. Write s=n-b, q=b-a.
# With U=H(1,2), C=H(1,b), A=H(a,a+1), elimination gives
# n*b*(q+s)*W = n*b*(q+s)*H(a,b)-n*q*(q+s)*C-n*b*s*A+q*s*(q+s)*U.
# For s>=r+1 all four H's equal U. For s<=r and q+s>=r+2,
# (b/a)W = C-U + ((n-s)/n)*(q/(q+s))*U. Thus only the smallest
# such q needs testing if U has the required signed evaluations.
MAXR = 37
START = {r:max(41,2*r+8) for r in range(5,MAXR+1)}
END = max(START[r]+r+2 for r in START)
SHIFT = 640
BASE = 1 << SHIFT
MASK = BASE-1

class Node:
    def __init__(self,parent=None,m=None,save=False):
        self.snap = {} if save else None
        self.t = -1
        if parent is None:
            self.rank,self.off,self.aug,self.rows = 0,[],[],[]
        else:
            self.rank = parent.rank+m-1
            self.off,self.aug = parent.off[:],parent.aug[:]
            self.rows = [row[:max(0,self.rank-k)] for k,row in zip(parent.off,parent.snap[m])]
        self.off.append(self.rank)
        self.own = []
        self.aug.append(self.own)
        self.rows.append((1,) if self.rank<MAXR else ())

    def step(self):
        self.t+=1
        if self.t:
            self.rows=[tuple(a+b for a,b in zip((0,)+v,v+(0,)))[:max(0,MAXR-k)]
                       if v else () for k,v in zip(self.off,self.rows)]
        if self.snap is not None and self.t<=MAXR+2:
            self.snap[self.t]=self.rows[:]
        rank=self.rank+self.t
        cap=min(rank,MAXR)
        y=[0]*cap
        for k,aug,row in zip(self.off,self.aug,self.rows):
            for u,v in enumerate(row[:max(0,cap-k)]):
                if v:
                    y[k+u]+=v*aug[u]
        h=[0]
        prev=0
        for v in y:
            new=v-h[-1]-(prev<<SHIFT)
            prev=h[-1]
            h.append(new)
        if rank<MAXR:
            self.own.append(h[-1]+(prev<<SHIFT) if rank else 1)
        return tuple(h)

def table(node,offset):
    return [()] * offset + [node.step() for _ in range(END-offset+1)]

def unpack(v,d):
    p=[]
    for _ in range(d+1):
        a=v&MASK
        if a>=BASE//2:
            a-=BASE
        p.append(a)
        v=(v-a)>>SHIFT
    assert v==0
    return tuple(p)

def differences(v):
    ds=[]
    while v:
        ds.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    return ds

def separators(p):
    mx=max(p)
    rr=np.roots([c/mx for c in p[::-1]])
    assert all(v.real<0 and abs(v.imag)<1e-8*abs(v.real) for v in rr)
    roots=sorted(-v.real for v in rr)
    out=[]
    for a,b in zip(roots,roots[1:]):
        mid=sqrt(a*b)
        step=Q(2)**(floor(log2(mid))-5)
        v=round(mid/float(step))*step
        assert a<float(v)<b
        out.append(v)
    return tuple(out)

def test(p,sep):
    if p[0]<=0: return "constant"
    if p[-1]<=0: return "leading"
    for j,t in enumerate(sep,1):
        a,b=t.numerator,t.denominator
        assert b&(b-1)==0
        shift=b.bit_length()-1
        power=0
        v=p[-1]
        for c in p[-2::-1]:
            power+=shift
            v=(c<<power)-a*v
        if (v if not j%2 else -v)<=0:
            return j
    return None

start=time.monotonic()
empty=Node(save=True)
U=table(empty,0)
C,one={},{}
for s in range(1,MAXR+2):
    one[s]=Node(empty,s,True)
    C[s]=table(one[s],s)
A={}
for h in range(2,MAXR+3):
    A[h]=table(Node(one[h-1],1),h)

bad_tail,bad_mid={},{}
first={}
sep={}
nweights=Counter()
nmid=Counter()
for r,N in START.items():
    ds=differences([U[n][r] for n in range(N,N+r+1)])
    assert ds[-1]==0
    sep[r]=separators(unpack(ds[-2],(r-1)//2))
    bad_tail[r]=set()
    bad_mid[r]=set()
    for j,v in enumerate(ds[:-1]):
        why=test(unpack(v,(r-1)//2),sep[r])
        nweights[r]+=1
        if why is not None:
            bad_tail[r].add(('U',j,why))
    for n in range(41,N):
        if test(unpack(U[n][r],(r-1)//2),sep[r]) is not None:
            bad_mid[r].add(n)

for s in range(1,MAXR+1):
    for q in range(1,MAXR+3-s):
        h=s+q
        H=A[h] if q==1 else table(Node(one[s],q),h)
        for r in range(max(5,s,h-2),MAXR+1):
            N=START[r]
            d=(r-1)//2
            def numer(n):
                b=n-s
                return (n*b*h*H[n][r] - n*q*h*C[s][n][r]
                        - n*b*s*A[h][n][r] + q*s*h*U[n][r])
            # For fixed s,q the only growing block consists of additional
            # coloops before truncation. Flags of proper flats involve at
            # most r-1 such elements. H is polynomial of degree <=r-1 in n,
            # hence numer has degree <=r+1. Forward differences at N give
            # a binomial expansion valid for every integer n>=N.
            ds=differences([numer(n) for n in range(N,N+r+3)])
            assert ds[-1]==0,(s,q,r)
            for j,v in enumerate(ds[:-1]):
                p=unpack(v,d)
                why=test(p,sep[r])
                nweights[r]+=1
                if why is not None:
                    bad_tail[r].add((s,q,j,why))
                    first.setdefault(r,(s,q,j,why,p))
            for n in range(41,N):
                nmid[r]+=1
                if test(unpack(numer(n),d),sep[r]) is not None:
                    bad_mid[r].add(n)
    if s%8==0:
        print("s",s,"seconds",round(time.monotonic()-start,1),flush=True)

for r in START:
    print("r",r,"tail start",START[r],"Newton weights",nweights[r],
          "tail failures",len(bad_tail[r]),"finite uncertified n",sorted(bad_mid[r]),
          "first obstruction",str(first.get(r,())[:4]),flush=True)
print("totals",sum(nweights.values()),sum(nmid.values()),"sec",round(time.monotonic()-start,1))
for r in (5,17,37):
    print("limiting-uniform separators",r,tuple(map(str,sep[r])))
```
