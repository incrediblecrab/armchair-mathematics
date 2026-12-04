```python
from pathlib import Path
import sys
work = Path("/home/runner/work/_temp/w/lr_margin2_fhaddrem")
sys.path.insert(0,str(work))
import lr
src = r'''
import numpy as np
from itertools import combinations
from functools import cache
from collections import Counter
import lr

# x[r,i] counts letter i in row r of the straight tableau. This coordinate
# system glues the 6006 chain charts; a translated point may change charts.
edges=[(r,i) for r in range(3) for i in range(8)
       if i>=r and (r,i)!=(1,7)]
names=["x%d%d"%e for e in edges]+["d%d"%i for i in range(7)]
E=np.eye(len(names),dtype=int)
zero=0*E[0]
x=[[E[edges.index((r,i))] if (r,i) in edges else zero for i in range(8)] for r in range(3)]
d=E[len(edges):]
def add(xs):
    return sum(xs,zero)
rows=[add(row) for row in x]
cols=[add(x[r][i] for r in range(3)) for i in range(8)]
q=rows[1]
p=rows[0]-q
l=[add(d[i:]) for i in range(8)]
v=[a+b for a,b in zip(l,cols)]
equal=rows[1]-rows[2]
A={}
def ge(a,b):
    if np.any(a):
        k=tuple(map(int,a))
        A[k]=max(A.get(k,b),b)
    else:
        assert b<=0
for j in range(len(edges)):
    ge(E[j],0)
for i in range(7):
    ge(d[i],1)
    ge(v[i]-v[i+1],1)
ge(p,1)
ge(q,2)
for r in range(2):
    for i in range(8):
        ge(add(x[r][:i])-add(x[r+1][:i+1]),0)
for i in range(7):
    for r in range(3):
        ge(d[i]+add(x[s][i] for s in range(r))-add(x[s][i+1] for s in range(r+1)),0)
AM=np.array(list(A),dtype=int)
rhs=np.array(list(A.values()),dtype=int)
def hornvec(h):
    I,K,a,b=h
    return add(l[i] for i in I)-add(v[i] for i in K)+a*p+b*q
HM=np.array([hornvec(h) for h in lr.forms()],dtype=int)

def obj(t):
    return tuple(map(int,np.array(l)@t)),int(p@t),int(q@t),tuple(map(int,np.array(v)@t))
def enum(boundary):
    L,p,q,N=boundary
    w=[b-a for a,b in zip(L,N)]
    shape=(p+q,q,q)
    def rec(i,left,prev,word):
        if i==8:
            if not any(left):
                yield np.array([word[j][r] for r,j in edges]+[a-b for a,b in zip(L,L[1:])],dtype=int)
            return
        for c in range(max(0,w[i]-left[0]-left[1]),min(left[2],w[i],shape[1]-left[1]-(shape[2]-left[2]))+1):
            for b in range(max(0,w[i]-c-left[0]),min(left[1],w[i]-c,shape[0]-left[0]-(shape[1]-left[1]))+1):
                u=(w[i]-b-c,b,c)
                if i and any(L[i-1]-L[i]+sum(prev[:r])<sum(u[:r+1]) for r in range(3)):
                    continue
                yield from rec(i+1,tuple(a-b for a,b in zip(left,u)),u,word+(u,))
    yield from rec(0,shape,None,())
def triple_key(t):
    counts={(r,i):int(t[j]) for j,(r,i) in enumerate(edges)}
    rows=[[i+1 for i in range(8) for _ in range(counts.get((r,i),0))] for r in range(3)]
    cc=tuple(zip(*rows))
    assert all(a<b<c for a,b,c in cc)
    singles=rows[0][len(cc):]
    return tuple(sorted(Counter(cc).items())),tuple(singles)

def lin(a):
    s=[]
    for val,n in zip(a,names):
        if val==1: s.append(n)
        elif val==-1: s.append("(- %s)"%n)
        elif val: s.append("(* %d %s)"%(val,n))
    return lr.plus(s) if len(s)!=1 else s[0]

def system(hids=()):
    out=["(declare-const %s Int)"%n for n in names]
    for j,(a,b) in enumerate(zip(AM,rhs)):
        out+=["(define-fun s%d () Int (- %s %d))"%(j,lin(a),b),"(assert (>= s%d 0))"%j]
    out.append("(assert (= %s 0))"%lin(equal))
    out += ["(assert (>= %s 2))"%lin(HM[i]) for i in hids]
    return "\n".join(out)+"\n"
def rects():
    for r,s in combinations(range(3),2):
        for i,j in combinations(range(8),2):
            if all(e in edges for e in ((r,i),(r,j),(s,i),(s,j))):
                yield x[r][i]-x[r][j]-x[s][i]+x[s][j]

def predicate(m):
    delta=AM@m
    f=["(>= s%d %d)"%(i,-delta[i]) for i in np.flatnonzero(delta<0)]
    return "(and "+" ".join(f)+")" if f else "true"

def reject_moves(moves):
    # Every boundary with at most three points has a lexicographically least
    # anchor, with no decreasing feasible move and at most two increasing ones.
    pos,neg=[],[]
    seen=set()
    for m in moves:
        k=tuple(map(int,m))
        if k in seen: continue
        seen.add(k)
        assert any(k) and not any(k[len(edges):]) and not any(c@m for c in cols) and not any(r@m for r in rows)
        (pos if k>(0,)*len(k) else neg).append(predicate(m))
    out=["(assert (not %s))"%f for f in neg]
    out += ["(declare-const u%d Bool)"%i for i in range(len(pos))]
    out += ["(assert (= u%d %s))"%(i,f) for i,f in enumerate(pos)]
    # Sinz sequential counter: propagate "one so far", "two so far".
    for i in range(len(pos)):
        out+=["(declare-const a%d Bool)"%i,"(declare-const b%d Bool)"%i,
              "(assert (=> u%d a%d))"%(i,i)]
        if i:
            out+=["(assert (=> a%d a%d))"%(i-1,i),"(assert (=> b%d b%d))"%(i-1,i),
                  "(assert (=> (and a%d u%d) b%d))"%(i-1,i,i),
                  "(assert (not (and b%d u%d)))"%(i-1,i)]
    return "\n".join(out)+"\n"
'''
(work/"tab.py").write_text(src)
import tab as t
import numpy as np
for bd in [(lr.L,2,16,lr.N),
           ((27,16,13,9,6,3,2,0),1,14,(29,28,16,14,13,10,6,3)),
           ((13,12,9,7,5,3,2,0),2,10,(23,14,12,10,9,7,5,3))]:
    ts=list(t.enum(bd))
    ks=[t.triple_key(a) for a in ts]
    assert len(set(k for k,s in ks))==len(ts)
    for a in ts:
        assert t.obj(a)==bd and min(t.AM@a-t.rhs)>=0 and t.equal@a==0 and min(t.HM@a)==2
    if bd[0]==lr.L:
        assert len(ts)==61
        print("control by singles",sorted(t.Counter(s for k,s in ks).items()),flush=True)
    else:
        print("residual p,q,count",bd[1:3],len(ts),"first triple vector/singletons",ks[0],flush=True)

rs=list(t.rects())
moves=rs+[-a for a in rs]
B=t.reject_moves(moves)
print("free fixed-boundary coordinates, slack forms, signed rectangle moves:",len(t.edges)-10,len(t.AM),len(moves),flush=True)
hids=set()
for k in range(12):
    status,d=lr.solve(t.system(sorted(hids))+B,t.names,12000)
    if not d:
        print("unbounded superset iteration",k,status,"Horn rows",len(hids),flush=True)
        break
    a=np.array([d[n] for n in t.names],dtype=int)
    h=t.HM@a
    bad=np.flatnonzero(h<2)
    print("iter",k,"Horn rows/violated/min",len(hids),len(bad),int(min(h)),flush=True)
    if not len(bad):
        print("surviving anchor",t.obj(a),a.tolist(),flush=True)
        break
    # First add just the low-arity obstructions; other cuts can be separated later.
    take=sorted(bad,key=lambda j:(len(lr.forms()[j][0]) not in (1,7),sum(abs(t.HM[j])),int(h[j]),int(j)))[:24]
    hids.update(map(int,take))
np.save(work/"hids.npy",sorted(hids))
```
