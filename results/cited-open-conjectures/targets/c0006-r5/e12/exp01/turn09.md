```python
from itertools import combinations
from functools import reduce
from operator import or_
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

# Replace t vertices of M, allowing both their new positions and all their
# incident colours to change. Keep neither endpoint's incident colours fixed.
# First discard deletion sets whose surviving anchor cannot itself extend.
start = monotonic()
deadline = start + 245
n = 37
E = list(combinations(range(n), 2))
T1 = {1:[11,35,37,39],2:[8,9,10],3:[9,10],4:[7,8,9,35,37,39],
      5:[7,8,9,10,35,37,39],6:[8,9,10,11,35,37,39],8:[14],9:[14],
      30:[35,36],31:[35,38],32:[35,37,38],33:[35,37],34:[35,37,39]}
T3 = {1:[7,8,9,10,11],2:[7,37,38],3:[7,8,37,38],4:[10],
      5:[7,8,9,10,37,38],6:[8,9,10,11,37,38],32:[37,39],
      33:[37,38,39],34:[37,38]}
def middle(T):
    return {(i,j):(j-i>=6) ^ (j+2 in T.get(i+2,())) for i,j in E}
def union(it):
    return reduce(or_,it,0)

def prescreen(r,t):
    subsets = list(combinations(range(n),t))
    L = len(subsets)
    U = (1<<L)-1
    deleted = [bytearray((L+7)//8) for _ in range(n)]
    for s,indices in enumerate(subsets):
        for i in indices:
            deleted[i][s>>3] |= 1<<(s&7)
    K = [U ^ int.from_bytes(v,"little") for v in deleted]
    B = [[0]*n for _ in range(n)]
    R = [[0]*n for _ in range(n)]
    for i,j in E:
        (R if r[i,j] else B)[i][j] = K[i]&K[j]
    A=B
    for s in range(3,7):
        Q=[[0]*n for _ in range(n)]
        if s%2:
            for j in range(n):
                h=0
                for i in range(j-1,-1,-1):
                    Q[i][j]=B[i][j]&h
                    h |= A[i][j]
        else:
            for i in range(n):
                h=0
                for j in range(i+1,n):
                    Q[i][j]=B[i][j]&h
                    h |= A[i][j]
        A=Q
        if s==5: D=[union(row) for row in A]
        if s==6: F=[union(row[j] for row in A) for j in range(n)]
    P=R
    for s in range(3,7):
        Q=[[0]*n for _ in range(n)]
        for i,j in E:
            if j-i>=s-1:
                Q[i][j]=union(P[i][h]&R[h][j] for h in range(i+s-2,j) if r[h,j])
        P=Q
        if s==5: p5=[(i,j,P[i][j]) for i,j in E if P[i][j]]
    p6=[(i,j,P[i][j]) for i,j in E if P[i][j]]
    def fail(paths,X,Y):
        return union(m&X[i]&Y[j] for i,j,m in paths if X[i] and Y[j])
    xok=U ^ fail(p6,F,F)
    good=xok & ~fail(p6,D,D)
    for b in range(n):
        live=xok & D[b] & ~good
        if not live: continue
        Y=[U if i<b else 0 if i==b else D[i] for i in range(n)]
        good |= live & ~(fail(p6,Y,Y) | fail(p5,F,Y))
    raw=good.to_bytes((L+7)//8,"little")
    masks=[sum(1<<i for i in S) for k,S in enumerate(subsets) if raw[k>>3]>>(k&7)&1]
    return L,masks

def encode(r,t,masks):
    # Named vertices: x, 37 potentially retained anchors, t freely inserted
    # vertices in their mutual order, y. A monotone cut per insertion gives
    # its gap among the anchors; cuts themselves must be nondecreasing.
    top=1
    C=[[1]]
    def new():
        nonlocal top
        top+=1
        return top
    def clause(*ls):
        if 1 in ls: return
        vals=set(ls)-{-1}
        if not any(-z in vals for z in vals): C.append(sorted(vals))
    mem={}
    def gate(is_or,*ls):
        stop,skip=(1,-1) if is_or else (-1,1)
        if stop in ls: return stop
        vals=tuple(sorted(set(ls)-{skip}))
        if not vals: return skip
        if len(vals)==1: return vals[0]
        if any(-z in vals for z in vals): return stop
        tag=is_or,vals
        if tag in mem: return mem[tag]
        v=mem[tag]=new()
        if is_or: C.extend([[-w,v] for w in vals])
        else: C.append([-w for w in vals]+[v])
        return v
    def OR(*ls): return gate(True,*ls)
    def AND(*ls): return gate(False,*ls)
    ever=union(masks)
    always=reduce(int.__and__,masks)
    keep=[-1 if always>>i&1 else new() if ever>>i&1 else 1 for i in range(n)]

    # A reduced decision diagram permits precisely the prescreened deletions.
    nodes={m:1 for m in masks}
    bm={}
    for i in range(n-1,-1,-1):
        bit=1<<i
        nxt={}
        for p in {m&(bit-1) for m in nodes}:
            a,b=nodes.get(p,-1),nodes.get(p|bit,-1)
            k=keep[i]
            if k==1 or a==b: v=a
            elif k==-1: v=b
            elif (a,b)==(1,-1): v=k
            elif (a,b)==(-1,1): v=-k
            else:
                tag=(k,a,b)
                if tag not in bm:
                    z=bm[tag]=new()
                    clause(-z,-k,a)
                    clause(-z,k,b)
                v=bm[tag]
            nxt[p]=v
        nodes=nxt
    clause(nodes[0])
    y=38+t
    anchors=[i+1 for i in range(n) if keep[i]!=-1]
    ins=list(range(38,y))
    V=[0,*anchors,*ins,y]
    K={i:keep[i-1] if i in anchors else 1 for i in V}
    before={}
    for s in ins:
        for i in anchors: before[i,s]=new()
        for a,b in zip(anchors,anchors[1:]): clause(-before[b,s],before[a,s])
    for s,w in zip(ins,ins[1:]):
        for i in anchors: clause(-before[i,s],before[i,w])
    def lt(i,j):
        if (i,j) in before: return before[i,j]
        if (j,i) in before: return -before[j,i]
        return 1 if i<j else -1

    col={}
    R,B={},{}
    for a,b in combinations(V,2):
        v=col[a,b]=(1 if r[a-1,b-1] else -1) if a in anchors and b in anchors else new()
        for i,j in ((a,b),(b,a)):
            l=lt(i,j)
            if l==-1: continue
            if v!=-1: R[i,j]=AND(l,v)
            if v!=1: B[i,j]=AND(l,-v)

    # In each recurrence, only a vertex turning into an interior vertex
    # needs a keep literal. The two outside endpoints are tested at closure.
    def compose(p,q):
        out={}
        for i in V:
            for j in V:
                if i==j or lt(i,j)==-1: continue
                z=OR(*(AND(p[i,h],K[h],q[h,j]) for h in V
                       if (i,h) in p and (h,j) in q))
                if z!=-1: out[i,j]=z
        return out
    two=compose(R,R)
    three=compose(two,R)
    for (i,j),v in R.items():
        for h in V:
            if (i,h) in three and (h,j) in three:
                clause(-v,-K[i],-K[h],-K[j],-three[i,h],-three[h,j])

    A=B
    for s in range(3,8):
        Q={}
        for (i,j),v in B.items():
            if s%2:
                p=OR(*(AND(lt(i,h),K[h],A[h,j]) for h in V
                       if h!=i and (h,j) in A and lt(i,h)!=-1))
            else:
                p=OR(*(AND(lt(h,j),K[h],A[i,h]) for h in V
                       if h!=j and (i,h) in A and lt(h,j)!=-1))
            z=AND(v,p)
            if z!=-1:
                if s==7: clause(-z,-K[i],-K[j])
                else: Q[i,j]=z
        A=Q
    return C,V,K,col,lt

def verify(V,K,col,lt,model):
    def val(v): return v==1 if abs(v)==1 else model[abs(v)-1]*v>0
    kept=[i for i in V if val(K[i])]
    v=sorted(kept,key=lambda j:sum(val(lt(i,j)) for i in kept if i!=j))
    assert len(v)==39 and all(val(lt(a,b)) for a,b in combinations(v,2))
    g=[[False]*39 for _ in range(39)]
    for i,j in combinations(range(39),2): g[i][j]=val(col[tuple(sorted((v[i],v[j])))])
    print("candidate order (x=0, anchors 1..37, inserted from 38):",v,flush=True)
    print("toggles relative to red iff j-i>=6:",
          {i+1:l for i in range(39) if (l:=[j+1 for j in range(i+1,39)
                                             if g[i][j]!=(j-i>=6)])},flush=True)
    total=red=blue=0
    for a,b,c,d,e,f,h in combinations(range(39),7):
        total+=1
        red+=g[a][b] and g[b][c] and g[c][d] and g[d][e] and g[e][f] and g[f][h] and g[a][h]
        blue+=not (g[a][h] or g[b][h] or g[b][f] or g[c][f] or g[c][e] or g[d][e])
    print("red edges; septuples/MC7/AP7",sum(map(sum,g)),total,red,blue,flush=True)
    assert (total,red,blue)==(15380937,0,0)

centres=[("single-blue",middle(T1)),("three-red",middle(T3))]
cached={}
for t in range(5):
    for name,r in centres:
        ct,masks=prescreen(r,t)
        cached[name,t]=masks
        print(name,"deleted",t,"eligible anchor subsets / all",len(masks),ct,
              "singleton deletions" if t==1 else "",
              [m.bit_length() for m in masks] if t==1 else "",flush=True)
        if t==0: assert not masks
print("prescreen seconds",round(monotonic()-start,1),flush=True)

found=False
for t,sec in [(1,10),(2,25),(3,38),(4,39)]:
    for name,r in centres:
        if found or monotonic()>=deadline: break
        masks=cached[name,t]
        if not masks: continue
        C,V,K,col,lt=encode(r,t,masks)
        with Solver(name="g4",bootstrap_with=C) as sl:
            rem=min(sec,deadline-monotonic())
            if rem<=0: break
            timer=Timer(rem,sl.interrupt)
            timer.start()
            t0=monotonic()
            try: ok=sl.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sl.clear_interrupt()
            print(name,"unrestricted replacements and positions",t,
                  "vars/clauses",sl.nof_vars(),len(C),"SAT",ok,
                  "seconds",round(monotonic()-t0,1),flush=True)
            if ok:
                verify(V,K,col,lt,sl.get_model())
                found=True
    if found: break
```
