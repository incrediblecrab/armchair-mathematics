```python
import itertools as it
import time
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import IDPool

# Audit the rank-seven dimension result. A negative move can become
# lex-positive under a triangle symmetry. In that orientation, one or
# two moves cannot justify an orthant cut; require three distinct moves.
start=time.monotonic()
n,cap=7,6
P=[(x,y) for x in range(n+1) for y in range(n+1-x)]
I=[p for p in P if min(*p,n-sum(p))>0]
dirs=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def plus(a,b):return a[0]+b[0],a[1]+b[1]
adj={p:{plus(p,d) for d in dirs}.intersection(P) for p in P}
edges=[];rows=[]
for p in P:
    for q in sorted(adj[p]):
        opp=adj[p]&adj[q]
        if p<q and len(opp)==2:
            edges.append((p,q))
            rows.append([int(a==p or a==q)-int(a in opp) for a in P])
H=np.array(rows,dtype=np.int64)
D=H[:,[P.index(p) for p in I]]
m,k=D.shape
def mask(js):return sum(1<<int(j) for j in js)
def ids(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z^=a
def bits(b):return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
pool=IDPool()
sol=Solver(name="cadical195")
def add(*c):sol.add_clause([int(x) for x in c])
T=[[0]+[pool.id() for _ in range(cap)] for i in range(m)]
for row in T:
    for a,b in zip(row[1:],row[2:]):add(-b,a)
stars=[]
for p in I:
    e=[edges.index(tuple(sorted((p,plus(p,d))))) for d in dirs]
    pairs=[(e[0],e[3]),(e[4],e[1]),(e[2],e[5])]
    stars.append((mask(a for a,b in pairs),mask(b for a,b in pairs),
                  [(1<<a)|(1<<b) for a,b in pairs]))
    for a,b in pairs:assert np.array_equal(H[a]-H[b],H[e[0]]-H[e[3]])
    t={s:pool.id() for s in range(1-cap,cap+1)}
    for s in range(2-cap,cap+1):add(-t[s],t[s-1])
    for a,b in pairs:
        for u in range(cap+1):
            for j in range(cap):
                add(*([-T[a][u]] if u else []),T[b][j+1],t[u-j])
                add(*([-T[b][u]] if u else []),T[a][j+1],-t[j-u+1])

sides=[[(i,0) for i in range(n+1)],[(n-i,i) for i in range(n+1)],
       [(0,i) for i in range(n+1)]]
E=np.eye(len(P),dtype=int)
F=[np.diff(E[[P.index(p) for p in side]],axis=0) for side in sides]
def support(form):
    f=linprog(np.ones(m),A_eq=H.T,b_eq=form,bounds=(0,None),method="highs")
    assert f.success
    for den in range(1,121):
        w=np.rint(den*f.x).astype(np.int64)
        if w.min()>=0 and np.array_equal(w@H,den*form):
            return mask(np.flatnonzero(w))
    raise ArithmeticError("uncertified boundary form")
def lr1(l,u,v):
    if any(a>b for a,b in zip(l,v)) or sum(l)+sum(u)!=sum(v):return False
    cells=[(i,j) for i in range(len(v)) for j in reversed(range(l[i],v[i]))]
    used=[0]*len(u);tab={}
    def rec(t):
        if t==len(cells):return 1
        i,j=cells[t];cnt=0
        for a in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(u)-1)+1):
            if used[a]==u[a] or (a and used[a]==used[a-1]):continue
            tab[i,j]=a;used[a]+=1;cnt+=rec(t+1);used[a]-=1;del tab[i,j]
            if cnt>=2:break
        return cnt
    return rec(0)==1
horn=0
for r in range(1,n):
    S=list(it.combinations(range(n),r))
    shape={s:tuple(a-j for j,a in reversed(list(enumerate(s)))) for s in S}
    bysize={}
    for s,l in shape.items():bysize.setdefault(sum(l),[]).append(s)
    for a,b in it.product(S,repeat=2):
        for c in bysize.get(sum(shape[a])+sum(shape[b]),[]):
            if not lr1(shape[a],shape[b],shape[c]):continue
            z=support(F[0][list(a)].sum(0)+F[1][list(b)].sum(0)-F[2][list(c)].sum(0))
            add(*(T[i][1] for i in ids(z)));horn+=1
gaps=[support(X[j]-X[j+1]) for X in F for j in range(n-1)]
G=[pool.id() for _ in gaps]
for g,lit in zip(gaps,G):
    for i in ids(g):add(-T[i][1],lit)
    add(-lit,*(T[i][1] for i in ids(g)))
pts=[s[i] for s in sides for i in range(1,n)]
sym=[]
for perm in it.permutations(range(3)):
    def tr(p):
        b=(*p,n-sum(p))
        return b[perm[0]],b[perm[1]]
    inds=[I.index(tr(p)) for p in I]
    ee=[edges.index(tuple(sorted((tr(a),tr(b))))) for a,b in edges]
    assert np.array_equal(D[np.ix_(ee,inds)],D)
    sym.append((np.argsort(inds),np.argsort(ee)))
    if perm==(0,1,2):continue
    pre=pool.id();add(pre)
    for a,p in zip(G,pts):
        b=G[pts.index(tr(p))]
        if a==b:continue
        add(-pre,-a,b)
        nxt=pool.id();add(-pre,a,b,nxt);add(-pre,-a,-b,nxt);pre=nxt
d2=[mask(np.flatnonzero(row%2)) for row in D]
def rank2(z):
    piv={}
    for i in ids(z):
        a=d2[i]
        while a:
            j=a.bit_length()
            if j not in piv:piv[j]=a;break
            a^=piv[j]
    return len(piv)
def close(z):
    while True:
        old=z
        for L,R,pairs in stars:
            if z&L and z&R:
                for q in pairs:
                    if z&q:z|=q
        if z==old:return z
bad=bytearray(1<<len(G));ng=0
for s in range(1,len(bad)):
    js=list(ids(s))
    if any(bad[s^(1<<j)] for j in js):bad[s]=1;continue
    z=0
    for j in js:z|=gaps[j]
    if rank2(close(z))>=k-2:
        add(*(G[j] for j in js));bad[s]=1;ng+=1

def make_dfs():
    tests=[[] for _ in I]
    for i,row in enumerate(D):
        js=np.flatnonzero(row)
        if not len(js):continue
        expr=''.join(('+' if row[j]>0 else '-')+'v'+str(j) for j in js)
        tests[js[-1]].append('r[%d]%s>=0'%(i,expr))
    code=['def moves(r,B):','    vals=[0]+[v for a in range(1,B+1) for v in (a,-a)]']
    ind='    '
    for j in range(k):
        code.append(ind+'for v%d in vals:'%j);ind+='    '
        if tests[j]:code.append(ind+'if not ('+' and '.join(tests[j])+'):continue')
    v=','.join('v%d'%j for j in range(k))
    code.append(ind+'if any(('+v+')):yield ('+v+')')
    ns={};exec('\n'.join(code),ns);return ns['moves']
moves=make_dfs()
def lexneg(v):return next(x for x in v if x)<0
def merge(A,B):
    a,b=A;c,d=B
    s,t=pool.id(),pool.id()
    add(-a,s);add(-c,s);add(-a,-c,t)
    if b:add(-b,t);add(-b,-c)
    if d:add(-d,t);add(-d,-a)
    return s,t

cheap=np.array(list(moves([1]*m,1)),dtype=np.int8)
binary=np.array(list(it.product((0,1),repeat=k))[1:],dtype=np.int8)
V=np.unique(np.vstack((cheap,binary,-binary)),axis=0)
neg=V[np.arange(len(V)),np.argmax(V!=0,axis=1)]<0
pos=V[~neg]
rawv=np.vstack((V[neg],pos,2*pos,3*pos))
known={v.tobytes() for v in rawv}
assert len(known)==len(rawv)
rawq=np.maximum(0,-rawv@D.astype(np.int8).T)
assert rawq.max()<=cap
uq,inv=np.unique(rawq,axis=0,return_inverse=True)
inv=inv.ravel();nn=int(neg.sum())
nc=np.bincount(inv[:nn],minlength=len(uq))
pc=np.bincount(inv[nn:],minlength=len(uq))
order=np.argsort(uq.sum(1),kind="stable")
uq,pc,nc=uq[order],pc[order],nc[order]
del rawq,rawv,inv,cheap,binary,V,pos
allpat=(1<<len(uq))-1
tables=[];groups=[]
for i in range(0,m,4):
    stop=min(i+4,m)
    word=uq[:,i:stop].astype(np.int32)@(8**np.arange(stop-i,dtype=np.int32))
    vals,ind=np.unique(word,return_inverse=True)
    ok=[[bits(uq[:,j]<=s) for s in range(cap+1)] for j in range(i,stop)]
    tab=[]
    for a in vals:
        b=allpat
        for j,row in enumerate(ok):b&=row[(int(a)>>(3*j))&7]
        tab.append(b)
    tables.append(tab);groups.append(ind)
signatures=np.stack(groups,axis=1)
forbid=ones=twos=0
leaves=[];static=Counter()
for j,(r,sig) in enumerate(zip(uq,signatures.tolist())):
    b=allpat
    for tab,s in zip(tables,sig):b&=tab[s]
    if b&forbid:continue
    weight=int(pc[j]);lhs=[-T[i][r[i]] for i in np.flatnonzero(r)]
    if nc[j] or weight+(b&ones).bit_count()+2*(b&twos).bit_count()>=3:
        add(*lhs);forbid|=1<<j;static['lex' if nc[j] else 'three']+=1
    else:
        assert weight in (1,2)
        g=pool.id();add(g,*lhs);leaves.append((g,g if weight==2 else 0))
        if weight==1:ones|=1<<j
        else:twos|=1<<j
        static['guard weight '+str(weight)]+=1
del signatures,tables,groups,uq
while len(leaves)>1:
    leaves=[merge(leaves[i],leaves[i+1]) for i in range(0,len(leaves)-1,2)]+(
        leaves[-1:] if len(leaves)%2 else [])
root=leaves[0]
print("Horn, boundary cuts, initial moves, static constraints:",
      horn,ng,len(known),dict(static),flush=True)

def dimcut(z):
    if not len(z):return None
    a=D[z]
    f=linprog(-np.ones(len(z)),A_eq=a.T,b_eq=np.zeros(k),bounds=(0,1),method="highs")
    if f.success:
        for den in range(1,201):
            y=np.rint(den*f.x).astype(np.int64)
            if min(y)<0 or np.any(y@a):continue
            j=z[y>0]
            if rank2(mask(j))>=k-2:return j
            break
    return None

stats=Counter();done=[];stopped=False
for word in it.product((0,1),repeat=n-1):
    assumptions=[g if b else -g for g,b in zip(G,word)]
    while time.monotonic()-start<275:
        sol.conf_budget(18000)
        ret=sol.solve_limited(assumptions=assumptions)
        if ret is False:
            core=sol.get_core()
            if core is None:core=assumptions
            assert set(core)<=set(assumptions)
            add(*(-a for a in core))
            done.append(''.join(map(str,word)));break
        if ret is None:stats["conflict continuations"]+=1;continue
        model=sol.get_model()
        assert all(abs(model[i])==i+1 for i in range(cap*m))
        r=(np.array(model[:cap*m]).reshape(m,cap)>0).sum(1)
        for B in (1,2,3,4):
            found=list(it.islice(moves(r.tolist(),B),6))
            if len(found)>=3 or any(lexneg(v) for v in found):break
        if len(found)<3 and not any(lexneg(v) for v in found):
            j=dimcut(np.flatnonzero(r==0))
            if j is None:
                print("unresolved relaxation",word,r.tolist(),found,flush=True)
                stopped=True;break
            for pi,ri in sym:
                z=np.zeros(m,dtype=bool);z[j]=True
                add(*(T[i][1] for i in np.flatnonzero(z[ri])))
            stats["dimension models"]+=1;continue
        u=np.array(found,dtype=np.int8)
        q=np.maximum(0,-u@D.T)
        assert np.all(q<=r) and len(set(found))==len(found)
        for pi,ri in sym:
            vv=u[:,pi];qq=q[:,ri]
            assert np.array_equal(qq,np.maximum(0,-vv@D.T))
            negative=[]
            for w,cost in zip(vv,qq):
                negative.append(lexneg(w))
                key=w.tobytes()
                if key in known:continue
                known.add(key)
                lhs=[-T[i][cost[i]] for i in np.flatnonzero(cost)]
                if negative[-1]:
                    add(*lhs);stats["new negative moves"]+=1
                else:
                    g=pool.id();add(g,*lhs);root=merge(root,(g,0))
                    stats["new positive moves"]+=1
            if not any(negative) and len(vv)>=3:
                witness=vv[:3]
                assert len({tuple(w) for w in witness})==3 and np.all(witness.any(axis=1))
                c=np.maximum(0,-witness@D.T).max(0)
                add(*(-T[i][c[i]] for i in np.flatnonzero(c)))
            elif not any(negative):
                stats["short reoriented lists not blocked"]+=1
        stats["move models"]+=1
    else:
        print("time budget only; pending first-side gap word",word,flush=True)
        stopped=True
    if stopped:break
print("exactly infeasible canonical first-side words:",len(done),
      "last:",done[-1:] or None,"dynamic counts:",dict(stats),flush=True)
if len(done)==2**(n-1):
    assert sol.solve() is False
    print("Audited global UNSAT: rank 7, strict coefficient-one Horn inequalities, dimension >=3.")
```
