```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import defaultdict
from math import comb
import time

P = 1009
@lru_cache(None)
def comps(n, d):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comps(n-1,d-i))

def inc(a,j,k):
    return a[:j]+(a[j]+k,)+a[j+1:]

class Echelon:
    def __init__(self,p=P):
        self.p=p
        self.rows={}
    def add(self,r):
        p=self.p
        while r:
            j=max(r); a=r[j]
            if j not in self.rows:
                z=pow(a,-1,p)
                self.rows[j]={i:v*z%p for i,v in r.items()}
                return True
            for i,v in self.rows[j].items():
                w=(r.get(i,0)-a*v)%p
                if w: r[i]=w
                else: r.pop(i,None)
        return False
    def expressions(self,n):
        free=[i for i in range(n) if i not in self.rows]
        fi={j:i for i,j in enumerate(free)}
        expr=[]
        for j in range(n):
            if j in fi:
                expr.append({fi[j]:1})
                continue
            r={}
            for i,v in self.rows[j].items():
                if i!=j:
                    for k,u in expr[i].items():
                        r[k]=r.get(k,0)-u*v
            expr.append({k:w%self.p for k,w in r.items() if w%self.p})
        return len(free),expr

def delta(r,t):
    return tuple(max(0,(a-h+1)//2) for h,a in zip(r,t))

@lru_cache(maxsize=256)
def pure(u,C,q):
    # Shifted levels c >= 0. u are the integer residual totals at c=0.
    n=len(u); states=comps(n,C); ix={a:i for i,a in enumerate(states)}
    E=Echelon()
    for k in range(1,C+1):
        for a in comps(n,C-k):
            E.add({ix[inc(a,j,k)]:(1+q*(u[j]+2*a[j]))%P for j in range(n)})
        if len(E.rows)==len(states): break
    d,h=E.expressions(len(states))
    return d,{a:v for a,v in zip(states,h) if v}

def screen(r,B,q):
    n=len(r); width=0; raw=0; systems={}
    for t in comps(n,3):
        sh=delta(r,t); C=B-sum(sh)
        if C<0: continue
        raw+=len(comps(n,C))
        # Canonicalize independent pure systems under column permutations.
        order=tuple(sorted(range(n),key=lambda j:r[j]+2*sh[j]))
        u=tuple(r[j]+2*sh[j] for j in order)
        d,H=pure(u,C,q)
        if d:
            systems[t]=(sh,order,H,width)
            width+=d
    E=Echelon()
    for k in range(1,B+1):
        for s in range(1,min(3,2*k)+1):
            for t in comps(n,3-s):
                sh0=delta(r,t)
                for c in comps(n,B-k-sum(sh0)):
                    b=tuple(a+h for a,h in zip(c,sh0))
                    row={}
                    for j in range(n):
                        tt=inc(t,j,s)
                        if tt not in systems: continue
                        sh,order,H,start=systems[tt]
                        cc=tuple(b[i]+k*(i==j)-sh[i] for i in order)
                        h=H.get(cc)
                        if not h: continue
                        w=(1+q*(r[j]+2*b[j]))%P
                        for z,v in h.items(): row[start+z]=w*v%P
                    E.add({z:v for z,v in row.items() if v})
            if len(E.rows)==width: return raw,width,0
    return raw,width,width-len(E.rows)

r=(0,0,0,1,1)
for B in range(1,8):
    st=time.monotonic()
    a=screen(r,B,0); b=screen(r,B,1)
    print(r,B,a,b,round(time.monotonic()-st,2),flush=True)
```
