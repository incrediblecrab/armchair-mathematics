```python
from pathlib import Path
import sys, time, json
work = Path("/tmp/quadric_chow_z4xz4clk")
sys.path.insert(0,str(work))
src = r'''
from engine import *
import engine, json
from pathlib import Path

@cache
def sub(q,T):
    n=dim(T)
    ans=Counter()
    for w,m in hyp(q,T).items():
        for u,k in sub(q,w).items():
            ans[u]+=m*k
    for u,k in ans.items():
        div=qint(q,n-dim(u))
        assert k%div==0
        ans[u]=k//div
    ans[T]=1
    return dict(ans)

@cache
def retained(q,u,mask):
    c=counts(q,u)
    return c[0]+sum(c[i+1] for i in range(3) if mask>>i&1)-int(u[5]!=-2)

@cache
def spans(q,u,mask):
    k=retained(q,u,mask)
    assert k>=0
    return all(retained(q,w,mask)<k for w in hyp(q,u))

# F B = delta and H = F R give exactly the unique solution of B H = R.
# F_{0,t} needs only lower multiplicities inside t (not transitivity above t).
@cache
def fh(q,t,mask):
    n=dim(t)
    if n==0: return (1,), (1,)
    assert spans(q,t,mask)
    sums=[[0]*(i+1) for i in range(n)]
    for s,k in sub(q,t).items():
        if s==t or not spans(q,s,mask): continue
        row=sums[dim(s)]
        for j,c in enumerate(fh(q,s,mask)[0]): row[j]+=k*c
    F=[0]*(n+1)
    H=[0]*(n+1)
    for i,arr in enumerate(sums):
        e=n-i; sign=(-1)**e; acc=0
        for j in range(n+1):
            if j<=i: acc+=arr[j]
            if j>e: acc-=arr[j-e-1]
            F[j]-=sign*acc
        for j,b in enumerate(arr): H[j+e]+=sign*b
    H=[a+b for a,b in zip(H,F)]
    assert H[-1]==0 and H[:-1]==H[-2::-1] and H[0]>0
    return tuple(F),tuple(H[:-1])

def reps(q,r,d,v,m):
    # Outside: normalize <w,p>=1. Inside: normalize Q(p) within each
    # square class. Witt extension on span(w,p) proves transitivity in
    # each independent-vector case, even if its Gram matrix is singular.
    yield "outside",(r,0,d,False,v,-1,1,0,1)
    for i,u in enumerate(normals(q)):
        if not (m>>i)&1: continue
        yield ["inside0","inside+","inside-"][i],(r,0,d,False,v,-1,0,u,0)
        if v==0 and u==0: yield "normal",(r,0,d,False,v,1,0,0,0)

def sturm(P):
    S=aspoly(P); f=S.sqf_part()
    chain=f.sturm()
    def V(sig):
        a=[s for s in sig if s]
        return sum(s!=t for s,t in zip(a,a[1:]))
    return (S.degree(), f.degree(),
            V([sp.sign(g.LC())*(-1)**g.degree() for g in chain]),
            V([sp.sign(g.eval(0)) for g in chain]))

def run(q,r,d,v,selection,folder):
    rows=[]
    for m in range(8):
        if r==14 and -1 not in selection[f"{q},{d},{v}"][m]: continue
        top=plain(r,d,v)
        P=fh(q,top,m)[1]
        for name,t in reps(q,r,d,v,m):
            H=fh(q,t,m)[1]; G=gamma(H)
            cert=sturm(G)
            assert all(c>0 for c in G)
            record=dict(q=q,r=r,d=d,v=v,m=m,orbit=name,H=H,G=G,st=cert)
            if cert[1]!=cert[2]-cert[3]:
                h=aspoly(H).sqf_part()
                while not h.eval(0): h=h.exquo(sp.Poly(x,x))
                record["hit"]=(h.degree(),int(h.count_roots(-sp.oo,0)))
                print("POTENTIAL HIT",record,flush=True)
            elif r==14:
                record.update(hdir=compare(H,P),gdir=compare(G,gamma(P)),
                              hg=[str(b) for b in gap(H)],gg=[str(b) for b in gap(G)])
            rows.append(record)
    file=folder/f"pointed_{r}_{q}_{d}_{v}.json"
    file.write_text(json.dumps(rows,default=int))
    return rows
'''
(work/"pointed.py").write_text(src)
from pointed import *
sel=json.loads((work/"selection.json").read_text())
start=time.monotonic()
for d in (1,-1):
    for v in normals(3):
        rows=run(3,14,d,v,sel,work)
        print("rank 14, q=3",(d,v),"deletions",len(rows),
              "Sturm",dict(Counter(tuple(a["st"]) for a in rows)),
              "H-gap directions",dict(Counter(a.get("hdir") for a in rows)),
              "seconds",round(time.monotonic()-start,1),flush=True)
```
