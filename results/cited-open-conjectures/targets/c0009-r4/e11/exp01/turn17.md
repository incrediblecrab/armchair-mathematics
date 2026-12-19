```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
# These are the only open cut-1 cells after turn 16. The indices are
# lexicographic in the marked, naturally ordered 01-projection.
todo={38:[0,1,2,5],37:[0,1,2,3,5,6,7],36:[0,1,2,3,5,6,7,16],
      35:[0,1,2,3,4,5,6,7,9,16],34:[0,1,2,3,4,5,6,7,8,9,10,11,15,16,18]}
def ok(w,c):
    v=w[c:]+w[:c]; n=len(v); split=n-c; col=[1]*n
    for i in reversed(range(n-1)):
        row=1
        for j in range(i+1,n):
            if (v[i]<=v[j] if i<split<=j else v[i]>=v[j]):
                a,b=1+col[j],1+row
                if max(a,b)>=10:return False
                row,col[j]=max(row,a),max(col[j],b)
    return True
tr=[{}]
for ones in combinations(range(18),9):
    if any(v<2*i+1 for i,v in enumerate(ones)):continue
    w=bytes(int(j in ones) for j in range(18))
    for k in range(19):
        if not ok(w,k):continue
        u=0
        for a in w[:k]+b'\3'+w[k:]:
            if a not in tr[u]:tr[u][a]=len(tr);tr.append({})
            u=tr[u][a]
words=[]
def join(s,a,b,d):
    if len(s)==28:
        w=s[:1]+s[2:]
        if ok(w,1):words.append(w[1:]+b'\3'+w[:1])
        return
    A,B,D=tr[a],tr[b],tr[d]
    if len(s)==1:
        if 3 in A and 3 in B and 3 in D:join(s+b'\3',A[3],B[3],D[3])
        return
    if 0 in A and 0 in B:join(s+b'\0',A[0],B[0],d)
    if 1 in A and 0 in D:join(s+b'\1',A[1],b,D[0])
    if 1 in B and 1 in D:join(s+b'\2',a,B[1],D[1])
join(b'',0,0,0)
def key(w):return tuple(bytes(a for a in w if a in (h,h+1,3)) for h in (0,1))
tab={key(w):w for w in words}
opts=[sorted({t[h] for t in tab}) for h in (0,1)]
assert list(map(len,opts))==[23,46] and len(tab)==1058
slots=list(range(22,29))
cz=26
# IDs 0..26 are clique ranks in ANCHOR order; 27=z, 28..39
# outsiders in physical order. k=0, so that last chain is E then L.
def identities(w):
    seq=[27]*28; count=[0]*3
    for q in list(range(27,28))+list(range(26)):
        h=w[q]; seq[q]=9*h+count[h];count[h]+=1
    assert sorted(seq)==list(range(28))
    return seq

def build(z,aidx):
    ws=[tab[opts[0][aidx],b] for b in opts[1]]
    idseq=np.array([identities(w) for w in ws],np.int8)
    early=z-cz
    F=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1;return nv
    def add(*xs):
        if 1 not in xs:F.append([x for x in xs if x!=-1])
    @lru_cache(None)
    def oc(a):
        if not a:return -1
        if 1 in a or any(-v in a for v in a):return 1
        if len(a)==1:return next(iter(a))
        v=var();add(-v,*a)
        for t in a:add(-t,v)
        return v
    def Or(xs):return oc(frozenset(xs)-{-1})
    def And(*xs):return -Or(-x for x in xs)
    def flags(ks):
        ks=list(ks)
        if len(ks)==1:return {ks[0]:1}
        f={k:var() for k in ks};add(*f.values())
        for a,b in combinations(f.values(),2):add(-a,-b)
        return f
    B=list(flags(range(46)).values())
    def member(indices):
        indices=list(indices)
        return 1 if len(indices)==46 else Or(B[i] for i in indices)
    sym=[{int(u):member(np.flatnonzero(col==u)) for u in set(col)} for col in idseq.T]
    dom=[flags(range(22,27) if a<early else (27,28)) for a in range(12)]
    for i in range(11):
        for p,u in dom[i].items():
            for q,v in dom[i+1].items():
                if p>q:add(-u,-v)
    pre=np.argsort(idseq,axis=1)
    E={}
    for i,j in combinations(range(40),2):
        if i==27:e=-1
        elif j==27:e=1
        elif j<27 and i//9==j//9:e=-1
        elif j<27:
            # Convert physical core index to anchor rank.
            allowed=((pre[:,i]+1)%28)<((pre[:,j]+1)%28)
            if not allowed.any():e=-1
            else:
                e=var()
                add(-e,member(np.flatnonzero(allowed)))
        else:e=var()
        E[i,j]=e
    def edge(i,j):return E[min(i,j),max(i,j)]

    # Each singleton ordered subgraph (full clique plus outsider) gives
    # actual paper clauses. Two outsiders + 8 of the 9 clique vertices
    # give disjunctions of at most four blue edge variables.
    P=(0,9,1,8,2,7,3,6,4,5)
    @lru_cache(None)
    def patterns(r,s):
        seq=list(range(9))
        if s>=0:seq.insert(s,10)
        seq.insert(r,9); out=set()
        for sub in combinations(seq,10):
            for walk in (P,tuple(9-i for i in P)):
                out.add(frozenset(tuple(sorted((sub[a],sub[b]))) for a,b in zip(walk,walk[1:])
                                  if max(sub[a],sub[b])>=9))
        return [v for v in out if not any(w<v for w in out)]
    for h in range(3):
        natural=[u for u in idseq[0] if u//9==h and u!=27]
        assert all([u for u in row if u//9==h and u!=27]==natural for row in idseq)
        outsiderRanks=[]
        for x,ds in enumerate(dom,28):
            when=defaultdict(list)
            for p,ev in ds.items():
                earlier=(p<=cz)
                for u in natural:
                    # u must precede E, or follow L, in anchor order.
                    bef=(pre[:,u]<p)^((pre[:,u]<cz)!=earlier)
                    good=bef if earlier else ~bef
                    add(-ev,-edge(u,x),member(np.flatnonzero(good)))
                rank=(pre[:,natural]<p).sum(axis=1)
                for r in set(rank):
                    when[int(r)].append(And(ev,member(np.flatnonzero(rank==r))))
            D={r:Or(v) for r,v in when.items()}
            outsiderRanks.append(D)
            for r,t in D.items():
                for pat in patterns(r,-1):add(-t,*(edge(natural[a],x) for a,b in pat))
        for x,y in combinations(range(28,40),2):
            ids=natural+[x,y]
            for r,t in outsiderRanks[x-28].items():
                for s,v in outsiderRanks[y-28].items():
                    if r<=s:
                        for pat in patterns(r,s):
                            add(-t,-v,*(edge(ids[a],ids[b]) for a,b in pat))

    # Sorting adjacent red-connected vertices leaves every blue perimeter
    # unchanged: a perimeter using both would have to use their red edge.
    # Move L left and E right past their forbidden core contacts, then
    # stably sort the core by level (inversions are red). Now each blue
    # perimeter uses at most one vertex per clique, in 0,1,2 order.
    # z can be left out: any C5 via z needs a forward four-core-vertex path.
    outs=list(range(28,40))
    # Directed two- and three-edge reachability from/to the outsider chain.
    # Each equation below names the literal endpoints of its path exactly.
    path2={}
    for x,y in combinations(outs,2):
        path2[x,y]=Or(And(edge(x,t),edge(t,y)) for t in range(x+1,y))
    for x,y in combinations(outs,2):
        r3=Or(And(path2[x,t],edge(t,y)) for t in range(x+2,y))
        r4=Or(And(path2[x,t],path2[t,y]) for t in range(x+2,y-1))
        add(-edge(x,y),-r4)
        for a in range(27):add(-r3,-edge(a,x),-edge(a,y))
    # Two outsider endpoints and three clique vertices:
    # y -- clique0 -- clique1 -- clique2 -- x -- y.
    for h in range(9,18):
        first={y:Or(And(edge(y,a),edge(a,h)) for a in range(9)) for y in outs}
        last={x:Or(And(edge(h,b),edge(b,x)) for b in range(18,27)) for x in outs}
        for x,y in combinations(outs,2):add(-edge(x,y),-first[y],-last[x])
    # Three outsiders and two clique vertices, in any two distinct levels.
    for h in range(3):
        for d in range(h+1,3):
            for b in range(9*d,9*d+9):
                first={y:Or(And(edge(y,a),edge(a,b)) for a in range(9*h,9*h+9)) for y in outs}
                for x,y in combinations(outs,2):add(-path2[x,y],-first[y],-edge(b,x))

    # Physical red order: project clique ranks and gaps into each of the
    # forty physical positions. Keep the specific B-projection as an
    # assumption literal for exact accounting of any unfinished cells.
    places=[defaultdict(list) for _ in range(40)]
    for a,ds in enumerate(dom):
        for p,v in ds.items():places[p+a][28+a].append(v)
    for p in range(28):
        le=[1]+[Or(v for q,v in ds.items() if q<=p) for ds in dom]+[-1]
        for a in range(13):
            v=And(le[a],-le[a+1])
            if v!=-1:
                for u,t in sym[p].items():places[p+a][u].append(And(v,t))
    pos=[{u:Or(vs) for u,vs in ps.items()} for ps in places]
    for ps in pos:
        add(*ps.values())
        for p,q in combinations(ps.values(),2):add(-p,-q)
    red={}
    for i,j in combinations(range(40),2):
        tt=[(p,q,edge(u,v)) for u,p in pos[i].items() for v,q in pos[j].items() if u!=v]
        vals={e for p,q,e in tt}
        f=-next(iter(vals)) if len(vals)==1 else var();red[i,j]=f
        if len(vals)>1:
            for p,q,e in tt:add(-p,-q,e,f);add(-p,-q,-e,-f)
    def ext(carry,r,prev,ban):
        if ban:add(-r,-prev);return -1
        if carry==1 or r==prev==1:return 1
        if -1 in (r,prev) or r==-prev:return carry
        if carry==-1 and r==1:return prev
        if carry==-1 and prev==1:return r
        v=var();add(-carry,v);add(-r,-prev,v)
        return v
    L,H={},{}
    for w in range(1,40):
        for i in range(40-w):
            j=i+w
            for t in range(2,min(10,w+1)+1):
                L[t,i,j]=ext(L.get((t,i,j-1),-1),red[i,j],1 if t==2 else H[t-1,i+1,j],t==10)
                H[t,i,j]=ext(H.get((t,i+1,j),-1),red[i,j],1 if t==2 else L[t-1,i,j-1],t==10)
    def cap(xs,k,enc=EncType.seqcounter):
        nonlocal nv
        k-=xs.count(1);xs=[x for x in xs if abs(x)>1]
        if k<0:F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            nv=max(nv,f.nv);F.extend(f.clauses)
    for i in range(40):
        cap([-red[min(i,j),max(i,j)] for j in range(40) if j!=i],26 if 11<=i<=28 else 27)
    cap([-e for e in E.values()],284,EncType.cardnetwrk)
    return F,E,pos,B

def verify(m):
    def blue(i,j):return m[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,d):
        if blue(i,j):return 0
        if t==2:return 1
        if d==0:return sum(red(q,j,t-1,1) for q in range(i+1,j))
        return sum(red(i,q,t-1,0) for q in range(i+1,j))
    I,R=(sum(red(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
    C=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a) for a,b,c,d,e in combinations(range(40),5))
    return I,R,C

openbs={(z,a):set(range(46)) for z,aa in todo.items() for a in aa}
found=False; limited=[]; unseen=set(openbs)
# Favor the A-projections shared by many unknown anchors. Eliminate
# residual B choices individually only when the grouped solver stalls.
for z,a in sorted(openbs,key=lambda q:(q[1],-q[0])):
    if monotonic()-start>252:break
    unseen.remove((z,a));t0=monotonic()
    F,E,pos,B=build(z,a)
    with Solver(name='cadical195',bootstrap_with=F) as s:
        def solve(ass,budget):
            s.conf_budget(budget);return s.solve_limited(assumptions=ass)
        ans=solve([],30000)
        if ans is False:openbs[z,a].clear()
        elif ans is None:
            for b,v in enumerate(B):
                if monotonic()-start>257:break
                av=solve([v],2300)
                if av is True:ans=True;break
                if av is False:openbs[z,a].discard(b);s.add_clause([-v])
            if not openbs[z,a]:ans=False
        if ans:
            model=set(s.get_model())
            seq=[next(u for u,t in ps.items() if t in model) for ps in pos]
            assert sorted(seq)==list(range(40))
            m=[sum(1<<j for j,y in enumerate(seq) if x!=y and E[min(x,y),max(x,y)] in model) for x in seq]
            ct=verify(m);print("BLUE neighbor masks",m,"independent (I,R,C)",ct,flush=True)
            assert ct==(0,0,0);found=True
        if ans is None:limited.append((z,a))
        print("cut 1 z,A",z,a,"open B",sorted(openbs[z,a]),"conflicts",s.accum_stats()['conflicts'],
              "seconds",round(monotonic()-t0,1),"elapsed",round(monotonic()-start,1),flush=True)
    if found:break
still={(a,b) for (z,a),bb in openbs.items() for b in bb}
print("cut 1 independently outstanding (A,B) words",len(still),
      "cut 1 fully exhausted words",1058-len(still),
      "remaining cells by A",sorted(Counter(a for a,b in still).items()),
      "timed-out (z,A)",limited,"unattempted (z,A)",sorted(unseen))
print("whole word-cuts exhausted incl reflection",18888+2*(1058-len(still)),
      "remaining",4232+2*len(still))
```
