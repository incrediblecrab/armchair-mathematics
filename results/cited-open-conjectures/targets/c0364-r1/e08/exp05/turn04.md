```python
from collections import Counter
from time import monotonic

L=(2,2,1,1,0,0,0,0)
M=(3,2,2,1,1,1,0,0)
V=(4,3,3,2,1,1,1,1)
R=[v-l for v,l in zip(V,L)]
labels=[("zero",-1,-1)]
idx={}
for kind in "NBC":
    for i in range(8):
        for j in range(i+1):
            if (kind=="B" and j==0) or (kind=="C" and i==0):
                continue
            idx[kind,i,j]=len(labels)
            labels.append((kind,i,j))
N=lambda i,j: idx["N",i,j]
B=lambda i,j: idx.get(("B",i,j),0)
C=lambda i,j: idx["C",i,j]
fixed={0,B(1,1),*(N(i,0) for i in range(2,8))}
# Each identity has the form slack[a]+slack[b]=slack[c]+slack[d].
eq=[]
for i in range(1,8):
    for j in range(1,i+1):
        eq.append((B(i,j),N(i,j),B(i-1,j),N(i-1,j-1)))
        eq.append((C(i,j),N(i,j),C(i,j-1),N(i-1,j-1)))

def data(mask):
    b=[[0]*8 for _ in range(8)]
    b[0][0]=R[0]%2
    b[1][1]=b[0][0]
    b[1][0]=(M[0]-b[0][0])%2
    for i in range(2,7):
        for j in range(1,i):
            b[i][j]=mask&1
            mask>>=1
        b[i][i]=(R[i]-sum(b[i]))%2
    for j in range(8):
        b[7][j]=(M[j]-sum(b[i][j] for i in range(7)))%2
    assert all((sum(z)-r)%2==0 for z,r in zip(b,R))
    p=[0]*len(labels)
    c0=[[0]*8 for _ in range(8)]
    b0=[[0]*8 for _ in range(8)]
    for i in range(8):
        for j in range(i+1):
            p[N(i,j)]=b[i][j]
            if j:
                diff=sum(b[k][j-1] for k in range(i))-sum(b[k][j] for k in range(i+1))
                p[B(i,j)]=diff%2
                b0[i][j]=(1-diff)//2
            if i:
                diff=sum(b[i-1][:j])-sum(b[i][:j+1])
                p[C(i,j)]=(L[i-1]-L[i]+diff)%2
                c0[i][j]=(1+L[i-1]-L[i]-diff)//2
    assert not any(p[k] for k in fixed)
    rows=[(r+sum(bi))//2 for r,bi in zip(R,b)]
    cols=[(M[j]+sum(bi[j] for bi in b))//2 for j in range(8)]
    return p,c0,b0,rows,cols

def count(d,x,cap=4):
    # x bounds endpoint slacks from below. Write midpoint rows as
    # floor(E/2)+Z; shift the lower bounds on Z to zero.
    p,c0,b0,rows,cols=d
    lo=[[0]*8 for _ in range(8)]
    for i in range(8):
        for j in range(i+1):
            lo[i][j]=-(x[N(i,j)]//2)
    row=[rows[i]-sum(lo[i]) for i in range(8)]
    tgt=[cols[j]-sum(t[j] for t in lo) for j in range(8)]
    cs=[[] for _ in range(8)]
    bs=[[] for _ in range(8)]
    for i in range(8):
        for j in range(i):
            cs[i].append(c0[i][j]+x[C(i,j)]//2+sum(lo[i-1][:j])-sum(lo[i][:j+1]))
        bs[i]=[0]+[b0[i][j]+x[B(i,j)]//2+
                    sum(lo[k][j-1] for k in range(i))-sum(lo[k][j] for k in range(i+1))
                    for j in range(1,i+1)]
    used=[0]*8
    Z=[[0]*8 for _ in range(8)]
    total=0
    def visit(i):
        nonlocal total
        if i==8:
            total+=1
            return
        room=[tgt[j]-used[j] for j in range(i+1)]
        for j in range(1,i+1):
            room[j]=min(room[j],used[j-1]-used[j]+bs[i][j])
        if min(room)<0 or sum(room)<row[i]:
            return
        suffix=[0]*(i+2)
        for j in range(i,-1,-1):
            suffix[j]=suffix[j+1]+room[j]
        upper=[]
        above=0
        for j in range(i):
            upper.append(above+cs[i][j])
            above+=Z[i-1][j]
        zi=Z[i]
        def fill(j,rem):
            if j==i:
                if rem<=room[j]:
                    zi[j]=rem
                    used[j]+=rem
                    visit(i+1)
                    used[j]-=rem
                return
            for z in range(max(0,rem-suffix[j+1]),min(room[j],rem,upper[j]-row[i]+rem)+1):
                zi[j]=z
                used[j]+=z
                fill(j+1,rem-z)
                used[j]-=z
                if total>=cap:
                    return
        fill(0,row[i])
    visit(0)
    return total

def splits(x):
    # Deterministic closure: if one summand on the deficient side is
    # fixed, the other must absorb the entire deficit. Otherwise at
    # least one summand must exceed its lower bound by >=2.
    while True:
        changed=False
        pairs=[]
        for a,b,c,d in eq:
            diff=x[c]+x[d]-x[a]-x[b]
            if not diff:
                continue
            assert diff%2==0
            if diff<0:
                a,b,diff=c,d,-diff
            if a in fixed or b in fixed:
                assert a not in fixed or b not in fixed
                k=b if a in fixed else a
                x[k]+=diff
                changed=True
            else:
                pairs.append((a,b))
        if not changed:
            return pairs

def solve(d,maxdepth=7,budget=95):
    calls=0
    memo={}
    def rec(x,depth):
        nonlocal calls
        pairs=splits(x)
        key=tuple(x)
        if key in memo:
            return memo[key]
        if calls>=budget:
            return False
        calls+=1
        if count(d,x)>=4:
            memo[key]=True
            return True
        if depth>=maxdepth or not pairs:
            return False
        freq=Counter(k for pair in pairs for k in pair)
        # Prefer an identity both of whose branches also help other
        # violated identities. C(i,i) is not used in the witness test.
        def score(pair):
            a,b=pair
            def weight(k):
                t,i,j=labels[k]
                return (0 if t=="C" and i==j else 4)+freq[k]
            return min(weight(a),weight(b)),weight(a)+weight(b)
        for k in max(pairs,key=score):
            xx=x.copy()
            xx[k]+=2
            if not rec(xx,depth+1):
                return False
        memo[key]=True
        return True
    ok=rec(d[0].copy(),0)
    return ok,calls

start=monotonic()
hist=Counter()
roots=Counter()
unresolved=[]
nodes=0
largest=0
for k in range(32768):
    mask=(8468+10007*k)%32768
    d=data(mask)
    f=count(d,d[0])
    roots[f]+=1
    if f<4:
        ok,calls=solve(d)
        nodes+=calls
        largest=max(largest,calls)
        hist[(f,ok)]+=1
        if not ok:
            unresolved.append(mask)
    if (k+1)%2048==0:
        print("masks",k+1,"originally weak",sum(hist.values()),"still weak",len(unresolved),
              "nodes",nodes,"seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>230:
            break
print("roots",dict(sorted(roots.items())),"branch results",dict(sorted(hist.items())),
      "largest calls",largest,"remaining masks",len(unresolved),unresolved[:60],flush=True)
```
