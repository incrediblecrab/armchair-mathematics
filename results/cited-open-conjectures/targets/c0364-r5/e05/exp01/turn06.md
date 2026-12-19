```python
from pathlib import Path
src = r'''
import itertools as it
import time
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

n=7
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
stars=[]; starbits=[]
for p in I:
    e=[edges.index(tuple(sorted((p,plus(p,d))))) for d in dirs]
    pairs=[(e[0],e[3]),(e[4],e[1]),(e[2],e[5])]
    for a,b in pairs[1:]:
        assert np.array_equal(H[e[0]]-H[e[3]],H[a]-H[b])
    stars.append(pairs)
    starbits.append((mask(a for a,b in pairs),mask(b for a,b in pairs),
                     [(1<<a)|(1<<b) for a,b in pairs]))
def close(z):
    while True:
        old=z
        for L,R,pairs in starbits:
            if z&L and z&R:
                for pair in pairs:
                    if z&pair:z|=pair
        if z==old:return z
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

def support(form):
    f=linprog(np.ones(m),A_eq=H.T,b_eq=form,bounds=(0,None),method='highs')
    if f.success:
        for den in range(1,121):
            x=np.rint(f.x*den).astype(np.int64)
            if min(x)>=0 and np.array_equal(x@H,den*form):
                return mask(np.flatnonzero(x))
    return None

def schub(S):return tuple(a-j for j,a in reversed(list(enumerate(S))))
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
def lexneg(v):return next(x for x in v if x)!=0 and next(x for x in v if x)<0
def bits(b):return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")

def setup(cap=6):
    pool=IDPool();sol=Solver(name="g4")
    def add(*c):sol.add_clause([int(x) for x in c])
    T=[[0]+[pool.id() for _ in range(cap)] for i in range(m)]
    for row in T:
        for a,b in zip(row[1:],row[2:]):add(-b,a)
    for pairs in stars:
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
    horns=0;skips=0
    for r in range(1,n):
        S=list(it.combinations(range(n),r))
        shapes={s:schub(s) for s in S}
        bysize={}
        for s,l in shapes.items():bysize.setdefault(sum(l),[]).append(s)
        for a,b in it.product(S,repeat=2):
            l,u=shapes[a],shapes[b]
            for c in bysize.get(sum(l)+sum(u),[]):
                if not lr1(l,u,shapes[c]):continue
                z=support(F[0][list(a)].sum(axis=0)+F[1][list(b)].sum(axis=0)-F[2][list(c)].sum(axis=0))
                if z is None:skips+=1;continue
                add(*(T[i][1] for i in ids(z)));horns+=1
    print("strict coefficient-one Horn clauses, skipped:",horns,skips,flush=True)
    gaps=[support(X[i]-X[i+1]) for X in F for i in range(n-1)]
    assert None not in gaps
    G=[pool.id() for _ in gaps]
    for g,lit in zip(gaps,G):
        for i in ids(g):add(-T[i][1],lit)
        add(-lit,*(T[i][1] for i in ids(g)))

    pts=[s[i] for s in sides for i in range(1,n)]
    for perm in it.permutations(range(3)):
        if perm==(0,1,2):continue
        other=[]
        for x,y in pts:
            b=(x,y,n-x-y)
            other.append(G[pts.index((b[perm[0]],b[perm[1]]))])
        pre=pool.id();add(pre)
        for a,b in zip(G,other):
            if a==b:continue
            add(-pre,-a,b)
            nxt=pool.id()
            add(-pre,a,b,nxt);add(-pre,-a,-b,nxt)
            pre=nxt

    # A zero boundary gap forces all the rhombi of its exact positive
    # representation to vanish throughout the fiber, not just at the anchor.
    bad=bytearray(1<<len(G));ng=0
    for s in range(1,len(bad)):
        js=list(ids(s))
        if any(bad[s^(1<<j)] for j in js):bad[s]=1;continue
        z=0
        for j in js:z|=gaps[j]
        if rank2(close(z))>=k-2:
            add(*(G[j] for j in js));bad[s]=1;ng+=1
    print("minimal boundary cuts; zero-gap patterns excluded from dimension >=3:",
          ng,sum(bad),flush=True)

    cheap=np.array(list(moves([1]*m,1)),dtype=np.int8)
    binary=np.array(list(it.product((0,1),repeat=k))[1:],dtype=np.int8)
    v=np.unique(np.vstack((cheap,binary,-binary)),axis=0)
    q=np.maximum(0,-v@D.astype(np.int8).T)
    neg=v[np.arange(len(v)),np.argmax(v!=0,axis=1)]<0
    order=np.argsort(q.sum(axis=1),kind="stable")
    # Negative moves exclude their whole orthants at the lex-minimum.
    # Three copies of any positive move similarly exclude an orthant.
    def blockers(negative):
        minimal=[]
        for j in order:
            if neg[j]!=negative:continue
            a=q[j]
            s=bits(a>0)|(bits(a>1)<<m)
            if any((e&s)==e for e in minimal):continue
            minimal.append(s)
            h=1 if negative else 3
            add(*(-T[i][h*int(a[i])] for i in np.flatnonzero(a)))
        return len(minimal)
    nb,pb=blockers(True),blockers(False)
    pos=order[~neg[order]]
    guards=[]
    for j in pos[:13000]:
        for h in (1,2) if q[j].sum()<=6 else (1,):
            g=pool.id();guards.append(g)
            add(g,*(-T[i][h*int(q[j,i])] for i in np.flatnonzero(q[j])))
    for c in CardEnc.atmost(guards,2,vpool=pool).clauses:add(*c)
    print("lex blockers, triple-copy blockers, distinct positive guards:",
          nb,pb,len(guards),flush=True)

    # Bitsets also test double moves and all binary-support moves not
    # covered by the static guards.
    v=np.vstack((v[order],2*v[pos]))
    q=np.maximum(0,-v@D.astype(np.int8).T)
    order=np.argsort(q.sum(axis=1),kind="stable");v=v[order];q=q[order]
    neg=v[np.arange(len(v)),np.argmax(v!=0,axis=1)]<0
    ok=[[bits(q[:,i]<=a) for a in range(cap+1)] for i in range(m)]
    return sol,T,G,v,ok,bits(neg)

def dimcut(z):
    if not len(z):return None
    a=D[z]
    f=linprog(-np.ones(len(z)),A_eq=a.T,b_eq=np.zeros(k),bounds=(0,1),method="highs")
    if not f.success:return None
    for den in range(1,181):
        y=np.rint(den*f.x).astype(np.int64)
        if min(y)<0 or np.any(y@a):continue
        j=z[y>0]
        if rank2(mask(j))>=k-2:return j
        break
    return None

def run(seconds=258):
    start=time.monotonic();cap=6
    sol,T,G,v,ok,neg=setup(cap)
    allv=(1<<len(v))-1
    stats=Counter()
    for step in range(200000):
        if time.monotonic()-start>=seconds:
            print("time budget only",dict(stats),flush=True);return
        sol.conf_budget(18000)
        ret=sol.solve_limited()
        if ret is False:
            print("EXACT UNSAT, rank 7 strict Horn dimension >=3 branch",dict(stats),flush=True);return
        if ret is None:stats["conflict continuations"]+=1;continue
        model=set(sol.get_model())
        r=np.array([sum(t in model for t in row[1:]) for row in T],dtype=np.int64)
        f=allv
        for i in np.argsort(r):f&=ok[i][r[i]]
        if f&neg:
            u=v[[next(ids(f&neg))]]
        elif f.bit_count()>=3:
            u=v[list(it.islice(ids(f),3))]
        else:
            cut=dimcut(np.flatnonzero(r==0))
            if cut is not None:
                sol.add_clause([T[i][1] for i in cut]);stats["dimension"]+=1;continue
            for B in (1,2,3,4):
                small=list(it.islice(moves(r.tolist(),B),3))
                negative=[w for w in small if lexneg(w)]
                if negative or len(small)==3:break
            if not negative and len(small)<3:
                print("unresolved relaxation; cap, clipped slacks, gap word, bounded moves:",
                      cap,r.tolist(),[int(g in model) for g in G],small,dict(stats),flush=True);return
            u=np.array(negative[:1] or small)
        q=np.maximum(0,-u@D.T).max(axis=0)
        assert np.all(q<=r) and (len(u)==3 or lexneg(u[0]))
        sol.add_clause([-T[i][q[i]] for i in np.flatnonzero(q)])
        stats["lex" if len(u)==1 else "three moves"]+=1
        if step and step%2000==0:print("iterations",step,dict(stats),flush=True)
    print("iteration limit only",dict(stats))
if __name__=="__main__":run()
'''
p=Path("ktt_anchor_rank7_dim_v1.py")
if p.exists(): assert p.read_text()==src
else:
    with p.open("x") as f:f.write(src)
exec(compile(src,str(p),"exec"))
```
