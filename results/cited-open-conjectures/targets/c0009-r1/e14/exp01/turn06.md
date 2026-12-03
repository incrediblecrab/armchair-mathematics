```python
import time, random, bisect
from itertools import combinations
from functools import lru_cache
from threading import Timer
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
end = start + 278
rng = random.Random(490506)
blocks = [
    [512,928,1023,512,1023,512,1023,1023,1023],
    [1<<i for i in range(10)],
    [0,3,11,131,15,31,191,511,95,511,1023],
    [0,3,31,95]+[511]*6,
    [511,511,0,511,511,0,511,95,0],
]
off = np.cumsum([0]+list(map(len,blocks))).tolist()
n = off[-1]
U = np.triu(np.ones((n,n),dtype=np.int64),1)
S = U.copy()
P = None
for s,A in enumerate(blocks):
    S[off[s]:off[s+1],off[s]:off[s+1]] = 0
    if s<4:
        M = np.array([[(x&y)==(y if s==0 else x) for y in blocks[s+1]]
                      for x in A],dtype=np.int64)
        S[off[s]:off[s+1],off[s+1]:off[s+2]] = M
        P = M if P is None else P@M
S[:off[1],off[4]:] = P==0

edges = list(combinations(range(n),2))
def mat():
    return [[0]*n for _ in range(n)]
E = mat()
for v,(i,j) in enumerate(edges,1):
    E[i][j] = v
seed = [False]+[bool(S[e]) for e in edges]
red = [v for v in range(1,len(seed)) if not seed[v]]
blue = [v for v in range(1,len(seed)) if seed[v]]
sat = Solver(name='g4')
put = sat.add_clause
top = len(edges)
def fresh():
    global top
    top += 1
    return top

inside = {}
for m in range(2,12):
    l,h = mat(),mat()
    for i,j in edges:
        if j-i+1<m:
            continue
        x = E[i][j]
        l[i][j],h[i][j] = fresh(),fresh()
        put([x,l[i][j]] if m==2 else [x,-inside[m-1][1][i+1][j],l[i][j]])
        put([x,h[i][j]] if m==2 else [x,-inside[m-1][0][i][j-1],h[i][j]])
    for i,j in edges:
        if j-i+1>m:
            put([-l[i][j-1],l[i][j]])
            put([-h[i+1][j],h[i][j]])
    inside[m] = l,h
for i,j in edges:
    if j-i>=11:
        put([E[i][j],-inside[11][1][i+1][j]])
        put([E[i][j],-inside[11][0][i][j-1]])

reach = {1:E}
for r in (2,3):
    T = mat()
    for i,j in edges:
        if j-i>=r:
            T[i][j] = fresh()
            for v in range(i+1,j-r+2):
                put([-E[i][v],-reach[r-1][v][j],T[i][j]])
    reach[r] = T
for i,j in edges:
    for v in range(i+2,j-1):
        put([-reach[2][i][v],-reach[2][v][j],-E[i][j]])

# On an all-red rectangle, q low vertices and q high vertices can
# precede a low-first tail of length 12-2q. Starting high instead
# needs q-1 low vertices and a tail of length 13-2q. Only the FIRST
# tail vertex has to belong to the rectangle; the rest may reach the pivot.
cnt,rich = {},{}
for v in range(n):
    for r in (1,2,3):
        for side in (0,1):
            order = range(v) if side==0 else range(n-1,v,-1)
            row = [0]*7
            flags = [0]+[fresh() for _ in range(5)]
            for a in order:
                x = reach[r][a][v] if side==0 else reach[r][v][a]
                if not x:
                    continue
                i,j = sorted((a,v))
                for q in range(1,6):
                    for prefix,m in ((q,12-2*q),(q-1,13-2*q)):
                        tail = inside[m][side][i][j]
                        if tail and (not prefix or row[prefix]):
                            put([-x,-tail,flags[q]]+([-row[prefix]] if prefix else []))
                new = [0]*7
                for q in range(1,7):
                    if q>1 and not row[q-1]:
                        break
                    new[q] = fresh()
                    put([-x,new[q]]+([-row[q-1]] if q>1 else []))
                    if row[q]:
                        put([-row[q],new[q]])
                row = new
            cnt[v,r,side] = row
            rich[v,r,side] = flags+[row[6]]
def rectangle(i,j,r,s,bridge):
    for q in range(1,7):
        for a,b in [(rich[i,r,0][q],cnt[j,s,1][q]),
                    (cnt[i,r,0][q],rich[j,s,1][q])]:
            if a and b:
                put(([-bridge] if bridge else [])+[-a,-b])
for r in (1,2,3):
    for s in range(1,5-r):
        gap = 4-r-s
        if gap==0:
            for v in range(n):
                rectangle(v,v,r,s,0)
        else:
            for i,j in edges:
                if reach[gap][i][j]:
                    rectangle(i,j,r,s,reach[gap][i][j])

cap = 22
def merge(A,B):
    C = [0]+[fresh() for _ in range(min(cap+1,len(A)+len(B)-2))]
    for a in range(len(A)):
        for b in range(min(len(B),len(C)-a)):
            t = a+b
            if t:
                put(([-A[a]] if a else [])+([-B[b]] if b else [])+[C[t]])
            if t+1<len(C):
                put(([A[a+1]] if a+1<len(A) else [])+
                    ([B[b+1]] if b+1<len(B) else [])+[-C[t+1]])
    return C
def tree(V):
    if len(V)==1:
        return [0,V[0]]
    m=len(V)//2
    return merge(tree(V[:m]),tree(V[m:]))
def group(v):
    a,b=edges[v-1]
    return 0 if b<19 else 1 if a>=30 else 2
local = [tree([v for v in red if group(v)==g]) for g in range(3)]
glob = merge(merge(local[0],local[1]),local[2])
for row in [*local,glob]:
    for a,b in zip(row[1:],row[2:]):
        put([-b,a])

R = U-S
def dp():
    A,D = [None,None,R],[None,None,R]
    for m in range(3,13):
        l,h = A[-1],D[-1]
        A.append(R*(h[::-1].cumsum(axis=0)[::-1]-h))
        D.append(R*(l.cumsum(axis=1)-l))
    return A,D
pure = set()
gm = [sum(1<<v for v in red if group(v)==g) for g in range(3)]
for f in [0]+blue:
    if f:
        R[edges[f-1]]=1
    A,D = dp()
    cum=np.cumsum(np.concatenate((A[12].ravel(),D[12].ravel()))).tolist()
    total=cum[-1]
    masks=set(pure)
    if not f or total>4:
        A=[None,None]+[x.tolist() for x in A[2:]]
        D=[None,None]+[x.tolist() for x in D[2:]]
        for rank in (range(total) if total<=200 else rng.sample(range(total),200)):
            z=bisect.bisect_right(cum,rank)
            idx=rank-(cum[z-1] if z else 0)
            h,ij=divmod(z,n*n)
            i,j=divmod(ij,n)
            cl=[E[i][j]]
            for m in range(12,2,-1):
                for t in range(i+1,j):
                    ways=A[m-1][i][t] if h else D[m-1][t][j]
                    if idx<ways:
                        break
                    idx-=ways
                else:
                    raise AssertionError("unranking")
                if h:
                    j=t
                else:
                    i=t
                h=1-h
                cl.append(E[i][j])
            mask=sum(1<<v for v in cl if not seed[v])
            if mask not in masks:
                put(cl)
                masks.add(mask)
    if not f:
        pure=masks.copy()
        assert len(pure)==4
    for g in range(3):
        ms=sorted(m for m in masks if not m & ~gm[g])
        best=0
        for trial in range(8):
            rng.shuffle(ms)
            used=k=0
            for m in ms:
                if not used&m:
                    used|=m
                    k+=1
            best=max(k,best)
        if best:
            put(([f] if f else [])+[local[g][best]])
    if f:
        R[edges[f-1]]=0

for a,b,c,d,e in combinations(range(n),5):
    C=(E[a][b],E[b][c],E[c][d],E[d][e],E[a][e])
    if sum(seed[v] for v in C)==4:
        put([-v for v in C])
def certify(model,k):
    yes={v for v in model if v>0}
    B=np.zeros_like(S)
    for v,e in enumerate(edges,1):
        B[e]=v in yes
    @lru_cache(None)
    def paths(i,j,m,h):
        if j-i+1<m or B[i,j]:
            return 0
        if m==2:
            return 1
        if h:
            return sum(paths(i,t,m-1,0) for t in range(i+1,j))
        return sum(paths(t,j,m-1,1) for t in range(i+1,j))
    cert=tuple(sum(paths(i,j,12,h) for i,j in edges) for h in (0,1))
    cert+=(int((B*np.linalg.matrix_power(B,4)).sum()),)
    plus=[e for e in edges if B[e] and not S[e]]
    minus=[e for e in edges if S[e] and not B[e]]
    assert len(plus)<=k and cert==(0,0,0)
    print("HIT K49: add",plus,"delete",minus,"certificate",cert,flush=True)

# Resume exactly the previous allocation search. On the k=15 plane
# only the first two coordinates are needed to identify an open box.
open15={
    1:[3,4,5,6,7,8], 2:[4,5,6,7], 3:[2,3,4,5,6,7,9,10],
    4:[2,3,4,5,6,7,10], 5:[1,2,3,4,5,6,7], 6:[1,2,3,4,5],
    7:[1,2,3,5], 8:[2,5], 11:[2,3],
}
assert sum(map(len,open15.values()))==45
def plane(k):
    return [(l,r,k-l-r) for l in range(k+1) for r in range(k-l+1)]
frontier=set()
def covered(p):
    return any(all(a<=b for a,b in zip(p,q)) for q in frontier)
def record(p):
    if covered(p):
        return
    frontier.difference_update([q for q in frontier if all(a<=b for a,b in zip(q,p))])
    frontier.add(p)
    put([local[g][z+1] for g,z in enumerate(p) if z<cap])
for l,r,c in plane(15):
    if r not in open15.get(l,[]):
        record((l,r,c))
put([glob[15]])
print("setup seconds",round(time.monotonic()-start,2),"variables/clauses",
      sat.nof_vars(),sat.nof_clauses(),"resuming 45 open boxes",flush=True)
sat.set_phases([v if seed[v] else -v for v in range(1,len(seed))])
timer=Timer(max(.01,end-time.monotonic()),sat.interrupt)
timer.daemon=True
timer.start()
try:
    hit=False
    for k in range(15,cap+1):
        ps=plane(k)
        ps.sort(key=lambda p:(min(p), p[2], p[0]))
        for limit in (1500,8000,40000,200000,10000000):
            for p in ps:
                if time.monotonic()>=end or hit:
                    break
                if covered(p):
                    continue
                ass=[-local[g][z+1] for g,z in enumerate(p)]
                sat.conf_budget(limit)
                res=sat.solve_limited(assumptions=ass,expect_interrupt=True)
                if res is True:
                    certify(sat.get_model(),k)
                    hit=True
                elif res is False:
                    core=set(sat.get_core() or [])
                    assert core<=set(ass)
                    record(tuple(z if a in core else cap for z,a in zip(p,ass)))
            rem=[p for p in ps if not covered(p)]
            print("cap",k,"remaining",len(rem),"/",len(ps),"conflict limit",limit,
                  "elapsed",round(time.monotonic()-start,2),flush=True)
            if hit or not rem or time.monotonic()>=end:
                break
        if hit or rem:
            if not hit:
                print("open cap",k,"(left,right) with other=k-left-right:",
                      [(l,r) for l,r,c in sorted(rem)],flush=True)
            break
        print("cap",k,"UNSAT with unrestricted deletions",flush=True)
        if k<cap:
            put([glob[k+1]])
finally:
    timer.cancel()
    timer.join()
    sat.delete()
```
