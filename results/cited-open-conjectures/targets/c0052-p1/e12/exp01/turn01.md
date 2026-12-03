```python
from pathlib import Path
src = r'''
from functools import cache
from math import comb
import numpy as np

# Basis: p^a times the DISTINCT orbit sum of y^b z^c under y <-> z, p=x-1.
states = [[(a,b,c) for a in range(6) for b in range(e,11,2)
           for c in range(e,b+1,2) if 2*a+b+c <= 10] for e in (0,1)]
idx = [{s:i for i,s in enumerate(ss)} for ss in states]

@cache
def entry(h,b,c,B,C,r):
    H = h+b+c+r-B-C
    if H < 0: return 0
    d = (B+C-b-c, b+r-B, c+r-C)
    if min(d)<0 or any(v%2 for v in d): return 0
    diag=[]; off=[]
    for v,k in zip((H,B,C),d):
        k//=2
        diag.append(comb(v+k,k))
        off.append(comb(v+k-1,k-1) if k else 0)
    x,y,z=diag
    i,j,k=off
    return x*y*z-x*j*k-y*i*k-z*i*j-2*i*j*k

@cache
def mat(r,e):
    # Rows are input states; multiplying a column pulls a functional back.
    out=states[e^(r%2)]
    ans=np.zeros((len(states[e]),len(out)),dtype=object)
    for i,(a,b,c) in enumerate(states[e]):
        for j,(A,B,C) in enumerate(out):
            if 2*A+B+C < 2*a+b+c: continue
            n=0
            for h in range(a+1):
                H=h+b+c+r-B-C
                if H<A: continue
                v=entry(h,b,c,B,C,r)
                if b!=c: v+=entry(h,c,b,B,C,r)
                n+=(-1)**(a-h)*comb(a,h)*comb(H,A)*v
            ans[i,j]=n
    assert min(ans.flat)>=0
    return ans

target=np.zeros((len(states[1]),3),dtype=object)
# If the first three ordinary coefficients are A,B,C, the gamma coefficients
# are A, B-4A, C-2B+2A.
for s,row in [((0,9,1),(1,-4,2)),((0,7,3),(0,1,-2)),((0,5,5),(0,0,1))]:
    target[idx[1][s],:]=row

def tails(beta=(),size=0,F=target,limit=11):
    yield beta,size,F
    for r in range(1,limit-size+1):
        e=1^((size+r)%2)
        yield from tails((r,)+beta,size+r,mat(r,e)@F,limit)

def actual(F):
    return tuple(F[idx[0][(0,0,0)]]+F[idx[0][(1,0,0)]])

def pairfail(rows):
    # For nonnegative-leading quadratics and nonconstant increasing lines.
    rows=[tuple(f) for f in rows if any(f)]
    for i,(a,b,c) in enumerate(rows):
        if c<0 or (c==0 and b<0): return ("orientation",i,rows[i])
        if c==b==0:
            if a>0: return ("positive constant",i,rows[i])
            continue
        D=b*b-4*a*c
        if D<0: return ("self",i,rows[i],D)
        for j,(u,v,w) in enumerate(rows[:i]):
            E=v*v-4*u*w
            K=2*b*v-4*(a*w+c*u)
            if K<0 and K*K>4*D*E:
                return ("pair",i,j,rows[i],rows[j],D,K,E)
    return None

grid=[(1,4),(1,3),(1,6),(1,2),(1,8),(2,5),(1,1)]
def sep(rows,p,q):
    return all(q*q*a-p*q*b+p*p*c<=0 for a,b,c in rows)
'''
Path("oddq4_experiment.py").write_text(src)
exec(src)

checked={9:[],11:[]}
from collections import Counter
found=Counter()
deg=Counter()
miss=[]
for beta,size,F in tails():
    if size in checked:
        a,b,c=actual(F)
        assert min(a,b,c)>0 and b*b>4*a*c
        checked[size].append((b*b-4*a*c,beta,(a,b,c)))
    for r in range(12-size,19):
        e=1^((size+r)%2)
        rows=(mat(r,e)@F).tolist()
        deg.update(("zero" if not any(f) else "quadratic" if f[2] else "linear" if f[1] else "constant") for f in rows)
        for s in grid:
            if sep(rows,*s):
                found[s]+=1
                break
        else:
            issue=pairfail(rows)
            found["bad pair" if issue else "grid miss"]+=1
            if len(miss)<5: miss.append((beta,r,issue,rows))
print("states",list(map(len,states)))
print("direct checks (count, minimum discriminant and witness)",{n:(len(L),min(L)) for n,L in checked.items()})
print("finite integer suffix checks, first separator -p/q",found,"row degrees",deg)
for m in miss: print("exception",m[:3],"nonzero rows",[(s,f) for s,f in zip(states[1^((sum(m[0])+m[1])%2)],m[3]) if any(f)])
```
