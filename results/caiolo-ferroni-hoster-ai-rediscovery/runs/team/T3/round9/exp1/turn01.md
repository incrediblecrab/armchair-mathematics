```python
import itertools
from fractions import Fraction
import numpy as np

pts = [(i % 3, i // 3) for i in range(9)]
lines = [sum(1 << i for i,(x,y) in enumerate(pts) if (a*x+b*y)%3 == c)
         for a,b in [(1,0),(0,1),(1,1),(1,2)] for c in range(3)]
N = np.array([[(l >> i) & 1 for l in lines] for i in range(9)], dtype=np.int32)
pc = np.array([i.bit_count() for i in range(512)], dtype=np.uint8)
sgn12 = np.array([(-1)**i.bit_count() for i in range(4096)], dtype=np.int8)

group = []
for a,b,c,d in itertools.product(range(3), repeat=4):
    if (a*d-b*c)%3:
        for h,k in pts:
            act = [0]
            for x,y in pts:
                bit = 1 << ((a*x+b*y+h)%3 + 3*((c*x+d*y+k)%3))
                act += [m|bit for m in act]
            group.append(act)
group = np.array(group, dtype=np.int16)
rep = group.min(axis=0)
reps = sorted({int(m) for m in rep if pc[m] >= 2}, key=lambda m:(pc[m],m))
assert len(group) == 432 and sum(np.count_nonzero(rep == u) for u in reps) == 502

def levels(n):
    ans = []
    for k in range(min(n,9)+1):
        els = np.array(list(itertools.combinations(range(n),k)), dtype=np.int32).reshape(-1,k) if k else np.empty((1,0),dtype=np.int32)
        masks = (1 << els).sum(axis=1, dtype=np.int32)
        ids = np.full(1 << n, -1, dtype=np.int32)
        ids[masks] = np.arange(len(masks))
        ans.append((els,masks,ids))
    return ans

def tables(move):
    # Seed with all nonzero square minors and maximize over submasks.
    # Appending a distinguished column is needed only for the two marked-pair orbits.
    A = N if move is None else np.column_stack((N, N[:,move] + (np.arange(9)==0)))
    nr,nc = A.shape
    rows,cols = levels(nr),levels(nc)
    seeds = [np.zeros((512,1 << nc),dtype=np.uint8) for _ in range(2)]
    prev = np.ones((1,1), dtype=np.int32)
    for k in range(1,10):
        R,rm,_ = rows[k]
        C,cm,_ = cols[k]
        j = C[:,-1]
        cj = cols[k-1][2][cm ^ (1 << j)]
        det = np.zeros((len(R),len(C)), dtype=np.int32)
        for t in range(k):
            i = R[:,t]
            ri = rows[k-1][2][rm ^ (1 << i)]
            term = A[i[:,None],j] * prev[ri[:,None],cj]
            det += term if (k-1-t)%2==0 else -term
        seeds[0][rm[:,None],cm] = k*(det%3 != 0)
        seeds[1][rm[:,None],cm] = k*(det != 0)
        prev = det
    out = []
    um = np.arange(512)
    deleted = um if move is None else um & ~1
    for z in seeds:
        for i in range(nc):
            v = z.reshape(512,-1,2,1 << i)
            np.maximum(v[:,:,1,:],v[:,:,0,:],out=v[:,:,1,:])
        for i in range(9):
            v = z.reshape(-1,2,1 << i,1 << nc)
            np.maximum(v[:,1,:,:],v[:,0,:,:],out=v[:,1,:,:])
        rr = z[511^deleted,:4096].copy()
        if move is not None:
            rr[1::2] = z[511^deleted[1::2],4096:]
        rr += pc[deleted,None]
        np.minimum(rr,8,out=rr)
        out.append(rr)
    return out

def gamma(table,u,ternary):
    subs = np.flatnonzero((np.arange(512) & u) == np.arange(512))
    rr = table[subs]
    ranks = rr.ravel()
    r,n = int(ranks[-1]), 12+int(pc[u])
    assert r == (8 if u else 6)
    K = 1+(r-1)//2
    m = np.arange(1 << n,dtype=np.int32)
    cl = m.copy()
    for j in range(n):
        b = 1 << j
        q = ranks.reshape(-1,2,b)
        cl.reshape(-1,2,b)[:,0,:] += (q[:,0,:]==q[:,1,:]).astype(np.int32) << j
    flats = m[cl==m]
    if ternary and u:
        assert cl[4095] == 4095 and ranks[4095] == 6
        assert len({int(cl[4095 | (1 << j)]) for j in range(12,n)}) == int(pc[u])
    fr = ranks[flats]
    byrank = [flats[fr==k] for k in range(r+1)]
    ids = np.empty_like(cl)
    for F in byrank:
        ids[F] = np.arange(len(F))
    # d and a count chains ending with a descent (or no comparison) and an ascent.
    shape = (n,len(byrank[1]),K)
    d,a = np.zeros(shape,np.int64),np.zeros(shape,np.int64)
    for j in range(n):
        assert cl[1 << j] == 1 << j
        d[j,ids[1 << j],0] = 1
    for k in range(1,r):
        F = byrank[k]
        shape = (n,len(byrank[k+1]),K)
        nd,na = np.zeros(shape,np.int64),np.zeros(shape,np.int64)
        greater = d.sum(0)+a.sum(0)
        less = np.zeros_like(greater)
        for j in range(n):
            greater -= d[j]+a[j]
            b = 1 << j
            G = cl[F|b]
            take = np.flatnonzero(((G^F) & (2*b-1)) == b)
            dest = ids[G[take]]
            np.add.at(nd[j],dest,greater[take])
            if k < r-1:
                np.add.at(na[j,:,1:],dest,less[take,:-1])
            less += d[j]
        d,a = nd,na
    g = tuple(map(int,d.sum(axis=(0,1))))
    parity = np.where(pc[subs]%2,-1,1).astype(np.int8)[:,None]*sgn12
    mu = int(parity.sum(where=(rr==r),dtype=np.int64))
    assert g[0] == (-1)**r * mu and min(g)>0
    return g

def disc(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d
def S(g):
    return Fraction(disc(g),(g[0]*g[3])**2)
def cuts(g):
    a,b,c,d = g
    return (-(1000*a-100*b+10*c-d), 8*a-4*b+2*c-d)

B = tables(None)
L = gamma(B[0],0,True)
def resid(g,s):
    return (g[0],) + tuple(g[i+1]-(s-1)*v for i,v in enumerate(L))

base = {}
allrows = []
def record(s,u,mark,w,weight,gs):
    g,q = gs
    row = (s,u,mark,w,weight,g,q)
    allrows.append(row)
    if min(disc(g),disc(q)) <= 0:
        print("NONPOSITIVE_DISCRIMINANT",row,disc(g),disc(q),flush=True)
    return row

print("point bit x+3y; marked point 0; mark 0 means x=0, mark 1 means x=1. G_L",L,flush=True)
for u in reps:
    s = int(pc[u])
    gs = tuple(gamma(t,u,i==0) for i,t in enumerate(B))
    base[u] = record(s,u,-1,u,int(np.count_nonzero(rep==u)),gs)
    print("BASE s mask orbit G3 GQ residual floor(S3) floor(SQ):",
          s,u,base[u][4],*gs,resid(gs[0],s),int(S(gs[0])),int(S(gs[1])),flush=True)
assert any(row[5]==(987,129355,1135366,1093972) for row in base.values())
best = {s:min((u for u in reps if pc[u]==s),key=lambda u:(S(base[u][5]),u)) for s in range(2,10)}
print("BEST BASE MASKS",best,flush=True)
for mark in (0,1):
    T = tables(mark)
    st = group[(group[:,1]==1) & (group[:,lines[mark]]==lines[mark])]
    for s,u in best.items():
        ws = sorted({int(st[:,w].min()) for w in np.flatnonzero(rep==u) if w&1})
        for w in ws:
            weight,rem = divmod((432//len(st))*len(set(st[:,w])),base[u][4])
            assert rem == 0
            gs = tuple(gamma(t,w,i==0) for i,t in enumerate(T))
            record(s,u,mark,w,weight,gs)
        print("DONE mark,s,#orbits",mark,s,len(ws),flush=True)

bench = Fraction(761899719272148281455,97155070713177708)
for s,u in best.items():
    rs = [row for row in allrows if row[0]==s and row[2]>=0]
    assert sum(row[4] for row in rs) == 12*s
    print("s",s,"original",u,"baseline S",S(base[u][5]))
    for mark in (0,1):
        subset = [row for row in rs if row[2]==mark]
        win = min(subset,key=lambda row:S(row[5]))
        counts = tuple(sum(S(row[5]).compare(S(base[u][5]))==v for row in []) for v in ()) if False else tuple(
            sum((S(row[5])<S(base[u][5]) if v<0 else S(row[5])==S(base[u][5]) if v==0 else S(row[5])>S(base[u][5])) for row in subset) for v in (-1,0,1))
        print(" MOVE mark,orbits,(lower,equal,higher),winning mask,G3,GQ,floor S3,floor SQ",
              mark,len(subset),counts,win[3],win[5],win[6],int(S(win[5])),int(S(win[6])))
    print(" below logged S (moves)",sum(S(row[5])<bench for row in rs))
for name,rows in [("base",list(base.values())),("moves",[row for row in allrows if row[2]>=0]),("all",allrows)]:
    win = min(rows,key=lambda row:S(row[5]))
    print(name,"count",len(rows),"best row",win,"disc",disc(win[5]),"S",S(win[5]),"residual",resid(win[5],win[0]))
    print(" field lowers D,S",sum(disc(row[5])<disc(row[6]) for row in rows),sum(S(row[5])<S(row[6]) for row in rows),
          "flat lowers S vs residual",sum(S(row[5])<S(resid(row[5],row[0])) for row in rows))
    for f in (5,6):
        print(" field",f,"min D, min cut margins",min(disc(row[f]) for row in rows),
              tuple(min(cuts(row[f])[i] for row in rows) for i in (0,1)))
```
