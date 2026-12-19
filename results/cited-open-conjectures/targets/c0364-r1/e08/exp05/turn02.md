```python
from pathlib import Path
import sys
from collections import Counter
from time import monotonic

work = Path("/tmp/lr_midpoint_5j399nqc")
sys.path.insert(0, str(work))
from midpoint import A, lr, endpoints

module = r'''
from functools import lru_cache
from midpoint import A

L,M,V=A
R=tuple(v-l for l,v in zip(L,V))
N=8

def parity(mask):
    # At W=0, N11=N22 and Ni1=0 for i>=3, since
    # W=(N11-N22)+sum_{i>=3}Ni1 is a sum of nonnegative integers.
    b=[[0]*N for _ in range(N)]
    b[0][0]=R[0]%2
    b[1][0]=(M[0]-b[0][0])%2
    b[1][1]=b[0][0]
    assert sum(b[1])%2==R[1]%2
    for i in range(2,7):
        for j in range(1,i):
            b[i][j]=mask&1
            mask >>= 1
        b[i][i]=(R[i]-sum(b[i]))%2
    assert mask==0
    for j in range(N):
        b[7][j]=(M[j]-sum(b[i][j] for i in range(7)))%2
    assert b[7][0]==0 and sum(b[7])%2==R[7]%2
    return tuple(map(tuple,b))

def ceilhalf(x):
    return (x+1)//2

@lru_cache(None)
def options(i,s):
    if i==0:
        return ((s,),)
    return tuple(p+(k,) for k in range(s+1) for p in options(i-1,s-k))

def universal(mask,cap=6,extra=None):
    # For any endpoint tableau E of this parity b, construct midpoint
    # tableaux as floor(E/2)+Z. Boundary row and letter sums fix those
    # of Z. In each LR inequality use only the least possible endpoint
    # slack, namely its parity. 'extra' may supply extra half-slacks.
    b=parity(mask)
    rows=[(R[i]+sum(b[i]))//2 for i in range(N)]
    cols=tuple((M[j]+sum(r[j] for r in b))//2 for j in range(N))
    cs=[[0]*N for _ in range(N)]
    bs=[[0]*N for _ in range(N)]
    for i in range(N):
        for j in range(i+1):
            if i:
                cs[i][j]=ceilhalf(L[i-1]-L[i]+sum(b[i][:j+1])-sum(b[i-1][:j]))
            if j:
                bs[i][j]=ceilhalf(sum(b[k][j] for k in range(i+1))
                                   -sum(b[k][j-1] for k in range(i)))
    # An additional guaranteed +2 on an endpoint slack loosens the
    # corresponding bound on Z by one, including for nonnegativity.
    lower=[[0]*N for _ in range(N)]
    if extra:
        for typ,i,j,h in extra:
            if typ=='c':
                cs[i][j]+=h
            elif typ=='b':
                bs[i][j]+=h
            elif typ=='n':
                lower[i][j]-=h
            else:
                raise ValueError(typ)
    shiftcols=[sum(lower[i][j] for i in range(N)) for j in range(N)]
    target=tuple(cols[j]-shiftcols[j] for j in range(N))
    for i in range(N):
        rows[i]-=sum(lower[i])
        for j in range(i+1):
            if i:
                cs[i][j]+=sum(lower[i-1][:j])-sum(lower[i][:j+1])
            if j:
                bs[i][j]+=sum(lower[k][j-1] for k in range(i))-sum(lower[k][j] for k in range(i+1))
    used=[0]*N
    def visit(i,above,left):
        if i==N:
            return 1
        room=[target[j]-used[j] for j in range(i+1)]
        for j in range(1,i+1):
            room[j]=min(room[j],used[j-1]-used[j]+bs[i][j])
        if min(room)<0 or sum(room)<rows[i]:
            return 0
        total=0
        opts=options(i,rows[i]) if i<7 else (tuple(target[j]-used[j] for j in range(N)),)
        for z in opts:
            if any(x>u for x,u in zip(z,room)):
                continue
            if i:
                upper=bottom=0
                ok=True
                for j,x in enumerate(z):
                    bottom+=x
                    if bottom>upper+cs[i][j]:
                        ok=False
                        break
                    if j<len(above):
                        upper+=above[j]
                if not ok:
                    continue
            for j,x in enumerate(z):
                used[j]+=x
            total+=visit(i+1,z,left-total)
            for j,x in enumerate(z):
                used[j]-=x
            if total>=left:
                return left
        return total
    return visit(0,(),cap)
'''
(work/"universal.py").write_text(module)
from universal import universal, parity, R

def wordmask(t,w):
    l,m,v=t
    rows=[]
    pos=0
    for x,y in zip(l,v):
        row=w[pos:pos+y-x]
        rows.append(tuple(row.count(j+1)%2 for j in range(8)))
        pos+=y-x
    bits=[rows[i][j] for i in range(2,7) for j in range(1,i)]
    mask=sum(x<<k for k,x in enumerate(bits))
    assert tuple(rows)==parity(mask)
    return mask

witness_masks=set()
for s in range(9):
    for e,C in endpoints(s):
        w=lr(e,1,True)
        if w:
            mask=wordmask(e,w[0])
            witness_masks.add(mask)
            assert universal(mask,7)<=lr(C,7)
print("bounded endpoint parity crosschecks passed; distinct first-witness masks",len(witness_masks),flush=True)

hist=Counter()
observed=Counter()
bad=[]
start=monotonic()
for mask in range(1<<15):
    f=universal(mask,6)
    hist[f]+=1
    if mask in witness_masks:
        observed[f]+=1
    if f<4:
        bad.append(mask)
    if mask%4096==4095:
        print("masks",mask+1,"histogram (6 means >=6)",dict(sorted(hist.items())),
              "seconds",round(monotonic()-start,1),flush=True)
(work/"bad_masks.txt").write_text(" ".join(map(str,bad)))
print("all endpoint parity classes",dict(sorted(hist.items())),"bounded observed",dict(sorted(observed.items())),
      "unresolved",len(bad),"first unresolved",bad[:30],flush=True)
```
