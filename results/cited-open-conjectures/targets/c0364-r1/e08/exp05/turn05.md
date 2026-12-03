```python
from collections import Counter
from math import inf
from time import monotonic

# Only the 49 masks not certified in turn 4.
masks=[25736,19080,27523,27136,27139,8704,26760,26761,27546,27549,2632,
       26768,26769,27162,27560,31880,28744,16384,26786,8736,10312,23072,
       28960,2472,512,16408,16416,29571,29572,8776,29184,2696,29187,8192,
       2704,28809,29594,4872,28816,29210,4880,28820,19016,0,26696,8841,
       8848,26705,16896]
L=(2,2,1,1,0,0,0,0)
M=(3,2,2,1,1,1,0,0)
V=(4,3,3,2,1,1,1,1)
R=[v-l for l,v in zip(L,V)]
labels=[("-",0,0)]
id={}
for t in "NBC":
    for i in range(8):
        for j in range(i+1):
            if (t=="B" and not j) or (t=="C" and not i):
                continue
            id[t,i,j]=len(labels)
            labels.append((t,i,j))
N=lambda i,j:id["N",i,j]
B=lambda i,j:id.get(("B",i,j),0)
C=lambda i,j:id["C",i,j]
fixed={0,B(1,1),*(N(i,0) for i in range(2,8))}
def parity(mask):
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
    x=[0]*len(labels)
    for i in range(8):
        for j in range(i+1):
            x[N(i,j)]=b[i][j]
            if j:
                x[B(i,j)]=(sum(b[k][j-1] for k in range(i))-sum(b[k][j] for k in range(i+1)))%2
            if i:
                x[C(i,j)]=(L[i-1]-L[i]+sum(b[i-1][:j])-sum(b[i][:j+1]))%2
    assert all(x[k]==0 for k in fixed)
    return x

# Each identity has the form sum(A)=sum(B). Include the three
# telescopings of B(i,j)-B(i-1,j)=C(i,j)-C(i,j-1)=N(i-1,j-1)-N(i,j).
eqs=set()
def identity(a,b):
    a=Counter(k for k in a if k not in fixed)
    b=Counter(k for k in b if k not in fixed)
    p=tuple(sorted((a-b).elements()))
    q=tuple(sorted((b-a).elements()))
    if p!=q:
        assert len(set(p))==len(p) and len(set(q))==len(q)
        eqs.add(tuple(sorted((p,q))))
for i in range(1,8):
    for j in range(1,i+1):
        for k in range(j,i+1):
            rr=range(k,i+1)
            identity([B(i,j)]+[N(r,j) for r in rr],
                     [B(k-1,j)]+[N(r-1,j-1) for r in rr])
            identity([B(i,j)]+[C(r,j-1) for r in rr],
                     [B(k-1,j)]+[C(r,j) for r in rr])
        for k in range(1,j+1):
            jj=range(k,j+1)
            identity([C(i,j)]+[N(i,s) for s in jj],
                     [C(i,k-1)]+[N(i-1,s-1) for s in jj])
            identity([C(i,j)]+[B(i-1,s) for s in jj],
                     [C(i,k-1)]+[B(i,s) for s in jj])
        for h in range(1,j+1):
            for typ in ("B","C"):
                neg=[B(i-t,j-t) if typ=="B" else C(i-t,j-t) for t in range(h)]
                pos=[B(i-t-1,j-t) if typ=="B" else C(i-t,j-t-1) for t in range(h)]
                identity([N(i,j)]+neg,[N(i-h,j-h)]+pos)
eqs=sorted(eqs,key=lambda pq:(sum(map(len,pq)),pq))
print("identities",len(eqs),flush=True)

def count(x,cap=4):
    # For endpoint multiplicities E let D_ij=(E_ij-x[Nij])/2.
    # Enumerate nonnegative Z for which D+Z is always a midpoint
    # tableau whenever every endpoint slack is >= its bound x.
    a=[[x[N(i,j)] if j<=i else 0 for j in range(8)] for i in range(8)]
    rows=[(r+sum(ai))//2 for r,ai in zip(R,a)]
    tgt=[(M[j]+sum(ai[j] for ai in a))//2 for j in range(8)]
    cs=[[(L[i-1]-L[i]+x[C(i,j)]-sum(a[i-1][:j])+sum(a[i][:j+1]))//2
         for j in range(i)] for i in range(8)]
    bs=[[0]+[(x[B(i,j)]-sum(a[k][j-1] for k in range(i))+sum(a[k][j] for k in range(i+1)))//2
             for j in range(1,i+1)] for i in range(8)]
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
        if min(room)<0 or sum(room)<rows[i]:
            return
        suffix=[0]*(i+2)
        for j in range(i,-1,-1):
            suffix[j]=suffix[j+1]+room[j]
        upper=[cs[i][j]+sum(Z[i-1][:j]) for j in range(i)]
        zi=Z[i]
        def fill(j,rem):
            if j==i:
                if rem<=room[j]:
                    zi[j]=rem
                    used[j]+=rem
                    visit(i+1)
                    used[j]-=rem
                return
            for z in range(max(0,rem-suffix[j+1]),min(room[j],rem,upper[j]-rows[i]+rem)+1):
                zi[j]=z
                used[j]+=z
                fill(j+1,rem-z)
                used[j]-=z
                if total>=cap:
                    return
        fill(0,rows[i])
    visit(0)
    return total

def closure(x,u):
    # Interval consequences only; an unbounded interval really has
    # infinite upper endpoint, so this imposes no endpoint size bound.
    for _ in range(10):
        changed=False
        for a,b in eqs:
            la=sum(x[k] for k in a)
            lb=sum(x[k] for k in b)
            for s,ls,other,lo in ((a,la,b,lb),(b,lb,a,la)):
                opens=[k for k in s if u[k]==inf]
                finite=sum(u[k] for k in s if u[k]!=inf)
                if not opens and finite<lo:
                    return False
                if len(opens)<=1:
                    for k in opens or s:
                        val=lo-finite+(0 if opens else u[k])
                        if val>x[k]:
                            if val>u[k]:
                                return False
                            assert (val-x[k])%2==0
                            x[k]=val
                            changed=True
                if not opens:
                    for k in other:
                        # lo was computed before this pass: recompute
                        # the other members rather than use a stale sum.
                        val=finite-sum(x[j] for j in other if j!=k)
                        if val<u[k]:
                            if val<x[k]:
                                return False
                            assert (val-x[k])%2==0
                            u[k]=val
                            changed=True
        if not changed:
            break
    return True

def reconstruct(x):
    a=[[x[N(i,j)] if j<=i else 0 for j in range(8)] for i in range(8)]
    l=[0]*8
    for i in range(7,0,-1):
        l[i-1]=l[i]+x[C(i,0)]+a[i][0]
    m=[sum(z[j] for z in a) for j in range(8)]
    v=[s+sum(z) for s,z in zip(l,a)]
    e=tuple(map(tuple,(l,m,v)))
    assert all(all(x>=y for x,y in zip(p,p[1:])) for p in e)
    assert l[1]+m[0]==v[1]
    assert all((u-z)%2==0 for p,q in zip(e,(L,M,V)) for u,z in zip(p,q))
    mid=tuple(tuple((u+z)//2 for u,z in zip(p,q)) for p,q in zip(e,(L,M,V)))
    return e,mid

t0=monotonic()
stats=Counter()
unresolved=[]
for mask in masks:
    nodes=[0]
    def solve(x,u,depth):
        nodes[0]+=1
        if depth>40 or nodes[0]>1600 or monotonic()-t0>235:
            return False
        if not closure(x,u):
            stats["contradiction"]+=1
            return True
        f=count(x)
        if f==4:
            stats["four"]+=1
            return True
        # A deficit on one side requires at least one of its nonfixed
        # coordinates to exceed its lower bound. Branch exhaustively.
        choices=[]
        for a,b in eqs:
            diff=sum(x[k] for k in a)-sum(x[k] for k in b)
            if diff:
                choices.append(tuple(k for k in (b if diff>0 else a) if u[k]>x[k]))
        if not choices:
            print("REALIZABLE LEAF",mask,"base count",f,"endpoint,midpoint",reconstruct(x),flush=True)
            raise SystemExit
        if () in choices:
            return True
        freq=Counter(k for s in choices for k in s)
        s=min(choices,key=lambda s:(len(s),-sum(freq[k] for k in s)))
        # Partition by the first coordinate in s which exceeds its lower bound.
        ub=u.copy()
        for k in sorted(s,key=lambda k:-freq[k]):
            y=x.copy()
            y[k]+=2
            if not solve(y,ub.copy(),depth+1):
                return False
            ub[k]=x[k]
        stats["split"]+=1
        return True
    ok=solve(parity(mask),[0 if k in fixed else inf for k in range(len(labels))],0)
    if not ok:
        unresolved.append(mask)
    print("mask",mask,"covered",ok,"nodes",nodes[0],"elapsed",round(monotonic()-t0,1),flush=True)
    if monotonic()-t0>235:
        unresolved.extend(masks[masks.index(mask)+1:])
        break
print("unresolved",unresolved,"proof tree totals",dict(stats),flush=True)
```
