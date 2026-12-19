```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
masks={0:168110929840439978,1:186142920535966376,
       2:190650918209847936|190650918209847968,
       3:191777917628317696|191777917628320256|191777917628318208|191777917628318336,
       4:192059667482935296}
remaining={0:list(range(29,40)),1:list(range(27,39)),2:list(range(26,38)),
           3:list(range(24,35)),4:list(range(27,32))}
def coreok(w,c):
    v=w[c:]+w[:c]; n=len(v); split=n-c; col=[1]*n
    for i in range(n-2,-1,-1):
        row=1
        for j in range(i+1,n):
            if (v[i]<=v[j] if i<split<=j else v[i]>=v[j]):
                a,b=1+col[j],1+row
                if max(a,b)>=10: return False
                row,col[j]=max(row,a),max(col[j],b)
    return True
tr=[{}]
for ones in combinations(range(18),9):
    if any(t<2*i+1 for i,t in enumerate(ones)): continue
    w=bytes(int(j in ones) for j in range(18))
    for c in range(19):
        if not coreok(w,c): continue
        node=0
        for a in w[:c]+b'\3'+w[c:]:
            if a not in tr[node]: tr[node][a]=len(tr); tr.append({})
            node=tr[node][a]
groups=defaultdict(list)
def join(s,a,b,d):
    if len(s)==28:
        c=s.index(3)
        if c in masks:
            w=s[:c]+s[c+1:]
            if coreok(w,c):
                groups[c,tuple(w[:c].count(h) for h in range(3))].append(w)
        return
    A,B,D=tr[a],tr[b],tr[d]
    if 0 in A and 0 in B: join(s+b'\0',A[0],B[0],d)
    if 1 in A and 0 in D: join(s+b'\1',A[1],b,D[0])
    if 1 in B and 1 in D: join(s+b'\2',a,B[1],D[1])
    if 3 in A and 3 in B and 3 in D: join(s+b'\3',A[3],B[3],D[3])
join(b'',0,0,0)
print("remaining word groups (cut, cyclic-prefix counts):",
      [(k,len(g)) for k,g in sorted(groups.items())],flush=True)

# Edge variables now name fixed vertices, not positions. Each level has
# IDs 9h,...,9h+8 IN NATURAL ORDER. IDs 28,...,39 are the twelve outsiders
# in natural order. ID 27 is z. Only their comparisons need SAT variables.
def build(c,pre,words):
    F=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(*xs):
        if 1 not in xs:
            F.append([x for x in xs if x!=-1])
    def Or(xs):
        a=frozenset(xs)-{-1}
        if 1 in a or any(-x in a for x in a): return 1
        if not a: return -1
        if len(a)==1: return next(iter(a))
        return or_cached(a)
    @lru_cache(None)
    def or_cached(a):
        v=var(); add(-v,*a)
        for x in a: add(-x,v)
        return v
    def And(*xs): return -Or(-x for x in xs)
    def exactly(ks):
        ks=sorted(ks)
        if len(ks)==1: return {ks[0]:1}
        f={k:var() for k in ks}
        add(*f.values())
        if len(ks)<9:
            for a,b in combinations(f.values(),2): add(-a,-b)
        else:
            cap(list(f.values()),1)
        return f
    def cap(xs,k,enc=EncType.seqcounter):
        nonlocal nv
        k-=xs.count(1); xs=[x for x in xs if abs(x)>1]
        if k<0: F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            nv=max(nv,f.nv); F.extend(f.clauses)

    pairs=[(0,1),(0,2),(1,2)]
    projs=[set(),set(),set()]; triples=set(); profiles=set()
    z=27-c
    slots=[(p,s) for p in range(29) for s in (0,1) if masks[c]>>(2*p+s)&1]
    for w in words:
        seq=w[c:]+b'\3'+w[:c]
        sig=tuple(bytes(h for h in seq if h in pair) for pair in pairs)
        triples.add(sig)
        for bag,t in zip(projs,sig): bag.add(t)
        for p,s in slots:
            # Remove a profile only for the side-availability condition.
            g=(c+p)%28
            if len(set(w[:g] if s==0 else w[g:]))==3:
                profiles.add(tuple(seq[:p].count(h) for h in range(3))+(int(p>z),s))
    opts=[exactly(bag) for bag in projs]
    if len(triples)!=len(projs[0])*len(projs[1])*len(projs[2]):
        ok=defaultdict(list)
        for a,b,d in triples: ok[a,b].append(opts[2][d])
        for a,u in opts[0].items():
            for b,v in opts[1].items(): add(-u,-v,*ok[a,b])
    who=[exactly(profiles) for _ in range(12)]
    lt={}
    def setlt(i,j,v):
        lt[i,j]=v; lt[j,i]=-v
    for h in range(3):
        for i,j in combinations(range(9*h,9*h+9),2): setlt(i,j,1)
        for r in range(9): setlt(9*h+r,27,1 if r<9-pre[h] else -1)
    for (a,b),opts_ab in zip(pairs,opts):
        tables={}
        for w in opts_ab:
            ar=[j for j,h in enumerate(w) if h==a]
            br=[j for j,h in enumerate(w) if h==b]
            tables[w]=[sum(t<u for t in br) for u in ar]
        for r in range(9):
            for s in range(9):
                f=[v for w,v in opts_ab.items() if tables[w][r]<=s]
                setlt(9*a+r,9*b+s,1 if len(f)==len(opts_ab) else Or(f))
    for i,op in enumerate(who,28):
        for h in range(3):
            for r in range(9):
                f=[v for q,v in op.items() if q[h]>r]
                setlt(9*h+r,i,1 if len(f)==len(op) else Or(f))
        f=[v for q,v in op.items() if q[3]]
        setlt(27,i,1 if len(f)==len(op) else Or(f))
    for i,j in combinations(range(28,40),2): setlt(i,j,1)

    def edge_status(i,j):  # i<j in the fixed-ID indexing, not the natural order
        if i<27 and j<27:
            if i//9==j//9: return -1
            q=lt[i,j]
            # An increasing level edge must go from i to j in anchor order.
            return -q if lt[i,27]!=lt[j,27] else q
        if i==27: return -1
        if j==27: return 1
        if i<27:
            h,r=divmod(i,9); op=who[j-28]
            f=[]
            for q,v in op.items():
                core_before=(q[h]>r) ^ ((lt[i,27]==1) != (not q[3]))
                if core_before==(q[4]==0): f.append(v)
            return 1 if len(f)==len(op) else Or(f)
        return 1
    E={}
    for i,j in combinations(range(40),2):
        permit=edge_status(i,j)
        if j==27: e=1
        elif permit==-1: e=-1
        else:
            e=var()
            add(-e,permit)
        E[i,j]=E[j,i]=e
    for i,j in combinations(range(28,40),2):
        for x in (0,1):
            for y in (0,1):
                rev=(x==0 and y==1)
                a=Or(v for q,v in who[i-28].items() if q[3:]==(x,int(rev)))
                b=Or(v for q,v in who[j-28].items() if q[3:]==(y,int(not rev)))
                add(-a,-b,-E[i,j])

    # Exact per-level ordered position of each vertex outside the level.
    # Compile path clauses supported on eight or nine members of that
    # red K9 plus at most two other vertices. Each has width at most four
    # before its order guards. No red-path count approximation is involved.
    P=[0,9,1,8,2,7,3,6,4,5]
    walks=(P,[9-x for x in P])
    @lru_cache(None)
    def small(r,s,kind):
        K=list(range(9)); out=[]
        seq=K[:]
        if kind==1:
            seq.insert(r,9)
            choices=[seq]
        else:
            seq.insert(s,10); seq.insert(r,9)
            choices=[[q for q in seq if q!=skip] for skip in K]
        for sq in choices:
            for walk in walks:
                ed=[]
                for a,b in zip(walk,walk[1:]):
                    i,j=sorted((sq[a],sq[b]))
                    if j>=9: ed.append((i,j))
                out.append(tuple(sorted(ed)))
        return set(out)

    for h in range(3):
        K=list(range(9*h,9*h+9)); others=[i for i in range(40) if i not in K]
        ranks={}
        for x in others:
            ranks[x]={}
            for r in range(10):
                u=And(lt[K[r-1],x] if r else 1,lt[x,K[r]] if r<9 else 1)
                if u==-1: continue
                ranks[x][r]=u
                for es in small(r,0,1):
                    add(-u,*(E[K[a],x] for a,b in es))
        for x,y in permutations(others,2):
            xy=lt[x,y]
            if xy==-1: continue
            mapping=K+[x,y]
            for r,ur in ranks[x].items():
                for s,us in ranks[y].items():
                    if r>s: continue
                    guard=And(ur,us,xy if r==s else 1)
                    if guard==-1: continue
                    for es in small(r,s,2):
                        add(-guard,*(E[mapping[a],mapping[b]] for a,b in es))

    # Order-independent decomposition into clockwise two-edge blue paths.
    # Transitivity forbids directed triangles in the comparison tournament.
    cyc={}
    for a,b,d in combinations(range(40),3):
        p,q,r=lt[a,b],lt[b,d],lt[d,a]
        add(-p,-q,-r); add(p,q,r)
        # Clockwise iff two of a<b, b<d, d<a hold.
        f=Or((And(p,q),And(q,r),And(r,p)))
        for i,k,j in ((a,b,d),(b,d,a),(d,a,b)):
            cyc[i,k,j]=f; cyc[j,k,i]=-f
    two={}
    for i,j in permutations(range(40),2):
        ab={(E[i,k],E[k,j],cyc[i,k,j]) for k in range(40) if k not in (i,j)}
        ab=[t for t in ab if -1 not in t]
        f=1 if (1,1,1) in ab else var() if ab else -1
        two[i,j]=f
        for a,b,t in ab: add(-a,-b,-t,f)
    for i,k,j in permutations(range(40),3):
        add(-cyc[i,k,j],-two[i,k],-two[k,j],-E[j,i])

    # Matching witnesses for each pair of red nine-cliques.
    for a,b in pairs:
        m={}
        for i in range(9*a,9*a+9):
            for j in range(9*b,9*b+9):
                e=E[i,j]
                if e!=-1:
                    v=var(); m[i,j]=v; add(-v,e)
        for i in range(9*a,9*a+9):
            vs=[v for (u,j),v in m.items() if u==i]; add(*vs); cap(vs,1)
        for j in range(9*b,9*b+9):
            vs=[v for (i,u),v in m.items() if u==j]; add(*vs); cap(vs,1)
    for i in range(40): cap([E[i,j] for j in range(40) if j!=i],27)
    cap([-E[i,j] for i,j in combinations(range(40),2)],284,EncType.cardnetwrk)

    # Count outsiders before z so an unresolved whole group can be split.
    d=[1]+[-1]*12
    for i in range(28,40):
        d=[1]+[Or((d[k],And(d[k-1],lt[i,27]))) for k in range(1,13)]
    anchor={z+k:And(d[k],-d[k+1] if k<12 else 1) for k in range(13)}
    return F,E,lt,anchor,(list(map(len,projs)),len(profiles))

def timed(s,ass,t):
    tm=Timer(t,s.interrupt); tm.daemon=True; tm.start()
    try: return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally: tm.cancel(); tm.join(); s.clear_interrupt()

def check_or_separate(s,E,lt):
    model=set(s.get_model())
    order=sorted(range(40),key=lambda i:sum(lt[j,i] in model for j in range(40) if j!=i))
    assert all(lt[i,j] in model for i,j in combinations(order,2))
    m=[sum(1<<j for j,y in enumerate(order) if x!=y and E[x,y] in model) for x in order]
    def blue(i,j): return m[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,d):
        if blue(i,j): return 0
        if t==2: return 1
        if d==0: return sum(red(k,j,t-1,1) for k in range(i+1,j))
        return sum(red(i,k,t-1,0) for k in range(i+1,j))
    I,R=(sum(red(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
    C=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a) for a,b,c,d,e in combinations(range(40),5))
    assert C==0
    if I==R==0:
        print("BLUE masks",m,"independent (I,R,C)",(I,R,C),flush=True)
        return True
    # Lazy exact general path clauses, guarded only by comparisons of
    # consecutive vertices in the required sorted ten-set.
    def walk(i,j,t,d,p):
        p=p+[j if d==1 else i]
        if t==2:
            yield p+[i if d==1 else j]; return
        for k in range(i+1,j):
            x,y=(i,k) if d==1 else (k,j)
            if red(x,y,t-1,1-d):
                yield from walk(x,y,t-1,1-d,p)
    for i,j in combinations(range(40),2):
        for d in (0,1):
            if red(i,j,10,d):
                for num,path in enumerate(walk(i,j,10,d,[])):
                    if num>=4: break
                    ed=[E[order[a],order[b]] for a,b in zip(path,path[1:])]
                    seq=[order[x] for x in sorted(path)]
                    cond=[-lt[a,b] for a,b in zip(seq,seq[1:])]
                    assert not any(v in model for v in ed+cond)
                    s.add_clause(list(set(ed+cond)-{-1}))
    return False

done=[]; limited=[]; unsplit=[]; found=False
for key in sorted(groups,key=lambda t:(-t[0],len(groups[t]))):
    if monotonic()-start>248: break
    c,pre=key; words=groups[key]; st=monotonic()
    F,E,lt,anchor,stats=build(c,pre,words)
    print("identity encoding",key,"words",len(words),"pair projections/profiles",stats,
          "clauses",len(F),"build",round(monotonic()-st,2),flush=True)
    with Solver(name='g4',bootstrap_with=F) as s:
        def run(ass,seconds):
            end=min(start+263,monotonic()+seconds)
            while end-monotonic()>0.05:
                v=timed(s,ass,end-monotonic())
                if not v: return v
                if check_or_separate(s,E,lt): return True
            return None
        # Previously discharged anchors need not be represented in this call.
        for j,ev in anchor.items():
            if j not in remaining[c]: s.add_clause([-ev])
        v=run([],12)
        left=[]
        if v is None:
            for j in remaining[c]:
                ev=anchor[j]
                if monotonic()-start>260: left.append(j); continue
                vj=run([ev],3)
                if vj is True: v=True; break
                if vj is None: left.append(j)
                else: s.add_clause([-ev])
            if not left and v is not True: v=False
        print("group",key,"result",v,"remaining anchors",left,"conflicts",s.accum_stats()['conflicts'],
              "elapsed",round(monotonic()-start,1),flush=True)
        if v is True: found=True; break
        if v is False: done.append(key)
        else: limited.append((key,left))
for key in groups:
    if key not in done and key not in [q for q,_ in limited]: unsplit.append(key)
new=2*sum(len(groups[key]) for key in done)
print("new exhausted word-cuts incl reflections",new,"cumulative",13368+new,
      "remaining",11868-new,"timeouts",limited,"unattempted groups",unsplit)
```
