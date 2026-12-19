```python
from collections import Counter
from time import monotonic

# Self-contained: no files or imports from an earlier run.
L=(2,2,1,1,0,0,0,0)
M=(3,2,2,1,1,1,0,0)
V=(4,3,3,2,1,1,1,1)
R=tuple(v-l for l,v in zip(L,V))
n=8

def parity(mask):
    b=[[0]*8 for _ in range(8)]
    # W=0 forces E11=E22 and Ei1=0 for i>=3 (one-based).
    b[0][0]=R[0]%2
    b[1][1]=b[0][0]
    b[1][0]=(M[0]-b[0][0])%2
    for i in range(2,7):
        for j in range(1,i):
            b[i][j]=mask&1
            mask >>= 1
        b[i][i]=(R[i]-sum(b[i]))%2
    for j in range(8):
        b[7][j]=(M[j]-sum(b[i][j] for i in range(7)))%2
    assert b[7][0]==0 and all((sum(row)-s)%2==0 for row,s in zip(b,R))
    return b

def universal(mask, cap=6, collect=False):
    # For every endpoint tableau E of this parity, floor(E/2)+Z
    # has the midpoint boundary. Count Z that work irrespective of
    # the magnitude of E. Each nonnegative endpoint LR slack is
    # at least its residue mod 2, yielding the ceil-half constants.
    b=parity(mask)
    row=[(r+sum(bi))//2 for r,bi in zip(R,b)]
    target=[(M[j]+sum(bi[j] for bi in b))//2 for j in range(8)]
    assert sum(row)==sum(target)
    cs=[[0]*8 for _ in range(8)]
    bs=[[0]*8 for _ in range(8)]
    for i in range(1,8):
        for j in range(i):
            cs[i][j]=(1+L[i-1]-L[i]+sum(b[i][:j+1])-sum(b[i-1][:j]))//2
        for j in range(1,i+1):
            bs[i][j]=(1+sum(b[k][j] for k in range(i+1))
                       -sum(b[k][j-1] for k in range(i)))//2
    used=[0]*8
    Z=[[0]*8 for _ in range(8)]
    found=[]
    total=0
    def visit(i):
        nonlocal total
        if i==8:
            total+=1
            if collect:
                found.append(tuple(map(tuple,Z)))
            return
        room=[target[j]-used[j] for j in range(i+1)]
        for j in range(1,i+1):
            room[j]=min(room[j],used[j-1]-used[j]+bs[i][j])
        if min(room)<0 or sum(room)<row[i]:
            return
        suffix=[0]*(i+2)
        for j in range(i,-1,-1):
            suffix[j]=suffix[j+1]+room[j]
        # prefix bound j=i is automatic: it is dominance of the
        # two consecutive outer-shape parts of the midpoint.
        upper=[]
        above=0
        for j in range(i):
            upper.append(above+cs[i][j])
            above+=Z[i-1][j]
        zi=Z[i]
        def fill(j,remaining):
            if total>=cap:
                return
            if j==i:
                if remaining<=room[j]:
                    zi[j]=remaining
                    used[j]+=remaining
                    visit(i+1)
                    used[j]-=remaining
                return
            lo=max(0,remaining-suffix[j+1])
            hi=min(room[j],remaining,upper[j]-row[i]+remaining)
            for x in range(lo,hi+1):
                zi[j]=x
                used[j]+=x
                fill(j+1,remaining-x)
                used[j]-=x
                if total>=cap:
                    break
        fill(0,row[i])
    visit(0)
    return found if collect else total

def tableaux(t):
    l,m,v=t
    cells=[(i,j) for i in range(8) for j in range(v[i],l[i],-1)]
    pos={p:k for k,p in enumerate(cells)}
    top=[pos.get((i-1,j),-1) for i,j in cells]
    right=[pos.get((i,j+1),-1) for i,j in cells]
    w=[0]*len(cells)
    used=[0]*8
    def visit(k):
        if k==len(w):
            a=[[0]*8 for _ in range(8)]
            for (i,_),j in zip(cells,w):
                a[i][j]+=1
            yield tuple(map(tuple,a))
            return
        lo=w[top[k]]+1 if top[k]>=0 else 0
        hi=w[right[k]] if right[k]>=0 else 7
        for j in range(lo,hi+1):
            if used[j]==m[j] or (j and used[j]==used[j-1]):
                continue
            used[j]+=1
            w[k]=j
            yield from visit(k+1)
            used[j]-=1
    yield from visit(0)

e=((6,2,1,1,0,0,0,0),M,(6,5,3,2,1,1,1,1))
C=tuple(tuple((x+y)//2 for x,y in zip(p,q)) for p,q in zip((L,M,V),e))
E,=tableaux(e)
cmats=set(tableaux(C))
assert len(cmats)==6
bits=[E[i][j]%2 for i in range(2,7) for j in range(1,i)]
m0=sum(x<<k for k,x in enumerate(bits))
assert parity(m0)==[[x%2 for x in r] for r in E]
zs=universal(m0,10000,True)
translated={tuple(tuple(x//2+z for x,z in zip(er,zr)) for er,zr in zip(E,Z)) for Z in zs}
assert len(translated)==len(zs) and translated<=cmats
print("minimum-example mask",m0,"universal witnesses",len(zs),"actual midpoint count",len(cmats),flush=True)

hist=Counter()
bad=[]
start=monotonic()
for k in range(32768):
    mask=(m0+10007*k)%32768
    f=universal(mask)
    hist[f]+=1
    if f<4:
        bad.append(mask)
    if (k+1)%2048==0:
        print("tested",k+1,"hist (6=>=6)",dict(sorted(hist.items())),
              "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>235:
            break
print("final",sum(hist.values()),dict(sorted(hist.items())),"unresolved",len(bad),
      "first unresolved masks",bad[:30],flush=True)
```
